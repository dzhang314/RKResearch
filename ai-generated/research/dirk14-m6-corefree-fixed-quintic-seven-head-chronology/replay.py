#!/usr/bin/env python3
"""Independent finite fixed-knot arithmetic for effective counts 5,6,8,9."""
from fractions import Fraction
from math import comb, isqrt, prod

D=(1,-27,225,-825,1485,-1287,429)
H8=tuple(sum((-1)**(n-j)*comb(n,j)*comb(n+j,j)
             for n in (6,7) if j<=n) for j in range(8))
PLACES=(1237,1361,202751,202987)

try:
    from flint import fmpz_mod_poly_ctx
except ImportError:
    fmpz_mod_poly_ctx=None


class Arithmetic:
    def __init__(self,p=None):
        self.p=p
    def c(self,x):
        return x%self.p if self.p else Fraction(x)
    def div(self,x,y):
        if self.p:
            y=y%self.p
            assert y!=0
            return self.c(x*pow(y,-1,self.p))
        return Fraction(x,y)
    def add(self,*ps):
        n=max(map(len,ps))
        return [self.c(sum(f[i] for f in ps if i<len(f))) for i in range(n)]
    def scale(self,a,f):
        return [self.c(a*c) for c in f]
    def mul(self,f,g):
        r=[0]*(len(f)+len(g)-1)
        for j,x in enumerate(f):
            for i,y in enumerate(g):
                r[i+j]=self.c(r[i+j]+x*y)
        return r
    def ev(self,f,x):
        v=0
        for c in reversed(f):
            v=self.c(c+x*v)
        return v
    def J(self,f,x):
        return self.c(sum(self.div(self.c(c*pow(x,j+1)),j+1) for j,c in enumerate(f)))
    def hull(self,rs):
        r=[1]
        for x in rs:
            r=self.mul(r,[-x,1])
        return r
    def lag(self,rs,r):
        q=self.hull(x for x in rs if x!=r)
        return self.scale(self.div(1,self.ev(q,r)),q)
    def interp(self,rs,ys):
        return self.add(*(self.scale(y,self.lag(rs,r)) for r,y in zip(rs,ys)))
    def trim(self,f):
        f=[self.c(x) for x in f]
        while f and f[-1]==0:
            f.pop()
        return f
    def rem(self,f,g):
        f,g=self.trim(f),self.trim(g)
        assert g
        while len(f)>=len(g):
            k=len(f)-len(g)
            s=self.div(f[-1],g[-1])
            f=self.trim(self.add(f,[0]*k+self.scale(-s,g)))
        return f
    def gcd(self,f,g):
        f,g=self.trim(f),self.trim(g)
        while g:
            f,g=g,self.rem(f,g)
        return self.scale(self.div(1,f[-1]),f)
    def rank(self,cols,n):
        mat=[[col[i] if i<len(col) else 0 for col in cols] for i in range(n)]
        used=0
        for c in range(len(cols)):
            j=next((j for j in range(used,n) if mat[j][c]!=0),None)
            if j is None:
                continue
            mat[used],mat[j]=mat[j],mat[used]
            mat[used]=self.scale(self.div(1,mat[used][c]),mat[used])
            for j in range(used+1,n):
                mat[j]=self.add(mat[j],self.scale(-mat[j][c],mat[used]))
            used+=1
            if used==n:
                break
        return used


def models(A, roots, a):
    rs=tuple(x for x in roots if x!=a)
    P=A.hull(rs)
    grid=(0,1)+roots
    Tb=A.mul([0,1],P)
    Sb=A.mul([1,-1],P)
    ta=A.J(Tb,a)
    T=[A.J(Tb,r) for r in rs]
    S=[A.c(A.J(Sb,1)-A.J(Sb,r)) for r in rs]
    beta=[A.J(A.lag(grid,r),1) for r in rs]
    dp=[A.ev(A.hull(x for x in rs if x!=r),r) for r in rs]
    fv=[A.c(-b*d*t*s) for b,d,t,s in zip(beta,dp,T,S)]
    F=A.interp(rs,fv)
    hats=[A.scale(A.div(1,r*(r-a)),A.mul([0,-a,1],A.lag(rs,r))) for r in rs]
    w=[A.div(t,ff) for t,ff in zip(T,fv)]
    def u(k,j):
        return A.c(sum(h[k]*r**j*z for h,r,z in zip(hats,rs,w)))
    small=[u(6,0),u(6,1),u(6,2),u(5,0),u(5,1)]
    u0,u1,u2,v0,v1=small
    d5=A.c(u0*v1-u1*v0)
    den=[A.c(-u1),u0]
    num=[A.c(-u2),u1]
    hp=A.interp(rs,[A.div(A.ev(H8,r),t) for r,t in zip(rs,T)])
    target=A.c(A.div(hp[3],hp[4])-P[4])
    # Coefficients of the degree-five R^*(x;t), as polynomials in t.
    ww=[]
    for r,z in zip(rs,w):
        ww.append(A.scale(z,A.mul(A.add(A.scale(r,den),A.scale(-1,num)),[r,-1])))
    R=[A.add(*(A.scale(h[k],rr) for h,rr in zip(hats,ww))) for k in range(7)]
    assert all(x==0 for x in R[6])  # exact leading cancellation, not truncated
    E=[[0],[0]]
    for j,(r,tt) in enumerate(zip(rs,T)):
        JR=A.add(*(A.scale(A.div(r**(k+1),k+1),R[k]) for k in range(6)))
        # Evaluate synthetic quotient F(x)/(x-t) at x=r; remainder F(t) ignored only on its roots.
        syn=[A.ev(F[i+1:],r) for i in range(4)]
        f=A.scale(A.div(1,tt),A.mul(JR,syn))
        lr=A.lag(rs,r)
        for i,k in enumerate((3,4)):
            E[i]=A.add(E[i],A.scale(lr[k],f))
    fixed=[ta,*T,*S,*beta,*dp,F[4],hp[4],A.ev(F,target),d5]
    return fixed, F, den, E[0], E[1], small, hp


def red(x,p):
    x=Fraction(x)
    return x.numerator*pow(x.denominator,-1,p)%p


def main():
    for p in PLACES:
        assert all(p%i for i in range(2,isqrt(p)+1))
        A=Arithmetic(p)
        roots=tuple(r for r in range(p) if A.ev(D,r)==0)
        assert len(roots)==6 and 0 not in roots and 1 not in roots
        assert A.scale(429,A.hull(roots))==[x%p for x in D]
        assert all(A.ev(H8,r)!=0 for r in roots)
        rows=[]
        extra=fmpz_mod_poly_ctx(p) if fmpz_mod_poly_ctx is not None else None
        for a in roots:
            data=models(A,roots,a)
            # Independently specialize the same rational fixed-knot functions over Q,
            # then reduce all coefficients. No unknown x or tableau parameter is reduced.
            check=models(Arithmetic(),roots,a)
            assert all(x==[red(y,p) for y in z] for x,z in zip(data,check))
            fixed,F,den,E3,E4,_,_=data
            assert all(fixed)
            assert len(A.gcd(F,den))==1
            assert len(A.gcd(A.gcd(F,E3),E4))==1
            # Independent module-column rank over F_p; no exact-degree requirement on E3/E4.
            for gs in ([den],[E3,E4]):
                cols=[A.rem([0]*j+g,F) for g in gs for j in range(4)]
                assert A.rank(cols,4)==4
            if extra is not None:
                Ff=extra(F)
                assert Ff.gcd(extra(den)).degree()==0
                assert Ff.gcd(extra(E3)).gcd(extra(E4)).degree()==0
            rows.append((prod(fixed[:21])%p,*fixed[-4:]))
        print(f"{p}: all six omitted labels; products {[prod(col)%p for col in zip(*rows)]}; "
              "six guarded denominator/unit-and-fit tests")
    print("Fraction replay, modular Euclid and independent quotient-column ranks agree; "
          + ("FLINT agrees." if fmpz_mod_poly_ctx is not None else "FLINT optional."))

if __name__=="__main__":
    main()
