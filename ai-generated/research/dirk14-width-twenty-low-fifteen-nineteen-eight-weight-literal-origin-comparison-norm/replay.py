#!/usr/bin/env python3
"""Exact comparison norm: degree, irreducibility, and the quadratic place."""

from hashlib import sha256
from itertools import combinations
from math import comb, lcm
import sys

from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx, nmod_poly


def legendre(n):
    return [(-1)**(n+j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]


def jacobi(n):
    return [(a+b)//2 for a,b in zip(legendre(n)[1:]+[0],legendre(n+1)[1:])]


J6,J7=jacobi(6),jacobi(7)
L7=legendre(7)
DEGREE=150
ROLES=[(i,j,k) for i,j in combinations(range(7),2) for k in range(7) if k not in (i,j)]
assert len(ROLES)==105


def integer_identities():
    # Scale the x J6 primitive by 2520; no rational division is approximated.
    scale=2520
    q=[0,0]+[scale*c//(2+i) for i,c in enumerate(J6)]
    ans=[0]*9
    for i,c in enumerate(J6):
        ans[i+1]+=scale*4//45*c
        ans[i+2]-=scale//6*c
    for i,c in enumerate(J7):
        ans[i+1]+=scale*7//90*c
    assert q==ans
    D=[i*c for i,c in enumerate(L7) if i]
    XD=[0]+D
    xm1D=[b-a for a,b in zip(D+[0],XD)]
    assert [56*j-56*l for j,l in zip(J7,L7)]==[7*x for x in xm1D]
    assert [56*j-56*l for j,l in zip(J6+[0],L7)]==[-8*x for x in xm1D]
    left=[a-56*b for a,b in zip(D+[0],L7)]
    E=[(i+2)*a for i,a in enumerate(D)]
    assert left==[a-b for a,b in zip(E+[0],[0]+E)]
    assert sum(D)==56 and sum(L7)==1
    assert J7[-1]==6435


def ev(c,x):
    y=0
    for a in reversed(c):
        y=y*x+a
    return y


def ev_derivative(c,x):
    return ev([j*a for j,a in enumerate(c) if j],x)


class FirstOrder:
    """Exact value and linear coefficient in the algebra of dual numbers."""

    def __init__(self,x,dx=0):
        self.x,self.dx=x,dx

    @classmethod
    def coerce(cls,x):
        return x if isinstance(x,cls) else cls(x)

    def __add__(self,y):
        y=self.coerce(y)
        return FirstOrder(self.x+y.x,self.dx+y.dx)

    __radd__=__add__

    def __neg__(self):
        return FirstOrder(-self.x,-self.dx)

    def __sub__(self,y):
        return self+-self.coerce(y)

    def __rsub__(self,y):
        return -self+y

    def __mul__(self,y):
        y=self.coerce(y)
        return FirstOrder(self.x*y.x,self.dx*y.x+self.x*y.dx)

    __rmul__=__mul__

    def __truediv__(self,y):
        y=self.coerce(y)
        # In a dual quotient the constant term is a unit.
        a=self.x/y.x
        return FirstOrder(a,(self.dx-a*y.dx)/y.x)

    def __pow__(self,n):
        assert n>=0
        if not n:
            return FirstOrder(1,0)
        return FirstOrder(self.x**n,n*(self.x**(n-1))*self.dx)

    def __eq__(self,y):
        y=self.coerce(y)
        return self.x==y.x and self.dx==y.dx


def scale(value,p,j):
    return value*pow(j,-1,p)


def primitive_over_x(h,tau,p):
    # Coefficients of integral_0^x (H(s)-H(tau))/(s-tau) ds, divided by x.
    q=[0]*(len(h)-1)
    q[-1]=h[-1]
    for j in range(len(q)-2,-1,-1):
        q[j]=h[j+1]+tau*q[j+1]
    return [scale(a,p,j+1) for j,a in enumerate(q)]


def norm(t,roots,p,direct):
    h=[0]+[a+t*b for a,b in zip(J7,J6+[0])]
    if direct:
        powers=[[r**j for j in range(8)] for r in roots]
        # Expand the antisymmetric numerator, then divide its monomials
        # exactly before evaluating. This also covers equal residue roots.
        def monomial(k,l,pr,ps):
            if k==l:
                return 0
            if k<l:
                return -monomial(l,k,pr,ps)
            return sum(pr[k-1-i]*ps[l+i] for i in range(k-l))
        a=[[scale(sum(h[n]*pr[n-1-k] for n in range(k+1,9)),p,k+1)
            for k in range(8)] for pr in powers]
        w={(i,j):[sum(c*monomial(k,l,powers[i],powers[j])
                      for l,c in enumerate(J6)) for k in range(8)]
           for i,j in combinations(range(7),2)}
        factors=[sum(x*y for x,y in zip(a[k],w[i,j])) for i,j,k in ROLES]
    else:
        pol=[primitive_over_x(h,r,p) for r in roots]
        f=[[ev(q,r) for r in roots] for q in pol]
        v=[ev(J6,r) for r in roots]
        factors=[]
        for i,j,k in ROLES:
            r,s=roots[i],roots[j]
            d=(f[k][i]*v[j]-f[k][j]*v[i])/(r-s) if r!=s else (
                ev_derivative(pol[k],r)*v[j]-f[k][j]*ev_derivative(J6,s))
            factors.append(d)
    a=1
    for c in factors:
        a=a*c
    return a,factors


def split(R,coeff,multiplicities):
    l,fac=R(coeff).factor()
    assert all(q.degree()==1 for q,_ in fac)
    rts=[-q[0]/q[1] for q,e in fac for _ in range(e)]
    assert len(rts)==len(coeff)-1
    if not multiplicities:
        assert all(e==1 for _,e in fac)
    want=R(coeff)
    got=R([l])
    for r in rts:
        got*=R([-r,1])
    assert got==want
    return rts


def prime_values(p,direct):
    K=fmpz_mod_poly_ctx(p)
    fields={}
    vals=[]
    for t in range(p):
        w=[x+t*y for x,y in zip(J7,J6+[0])]
        a=K(w)
        assert a.degree()==7
        m=lcm(*(q.degree() for q,_ in a.factor()[1]))
        if m not in fields:
            F=fq_default_ctx(p,m,var="z",fq_type="FQ_NMOD")
            fields[m]=fq_default_poly_ctx(F)
        roots=split(fields[m],w,True)
        y,_=norm(t,roots,p,direct)
        c=list(map(int,y.to_list()))
        assert all(x==0 for x in c[1:])
        vals.append(c[0])
    return vals


def interpolate(vals,p,direct):
    if direct:
        # The sum of nonzero k-th powers is 0, except for positive
        # multiples of p-1, where it is -1. All exponents here are <2(p-1).
        return nmod_poly([ -sum(a*pow(t,p-1-j,p) for t,a in enumerate(vals))
                            for j in range(DEGREE+1)],p)
    ys=vals[:DEGREE+1]
    fact=1
    x=nmod_poly([0,1],p)
    fall=nmod_poly([1],p)
    poly=nmod_poly([],p)
    for k in range(DEGREE+1):
        poly+=ys[0]*pow(fact,-1,p)*fall
        ys=[(b-a)%p for a,b in zip(ys,ys[1:])]
        fall*=x-k
        fact=fact*(k+1)%p
    return poly


def verify_prime(p,degrees,direct):
    assert p>DEGREE+1 and (J7[-1]*2520)%p!=0
    vals=prime_values(p,direct)
    pi=interpolate(vals,p,direct)
    assert pi.degree()==DEGREE and all(pi(t)==a for t,a in enumerate(vals))
    x=nmod_poly([0,1],p)
    q,r=divmod(pi,(x+1)**30)
    assert not r and q.degree()==120 and q(-1)!=0
    assert q.gcd(q.derivative()).degree()==0
    lead,fs=q.factor()
    assert sorted((f.degree(),e) for f,e in fs)==[(d,1) for d in degrees]
    K=fmpz_mod_poly_ctx(p)
    prod=nmod_poly([lead],p)
    opts={0}
    for f,e in fs:
        assert e==1 and K([int(x) for x in f.coeffs()]).is_irreducible()
        prod*=f
        opts|={d+f.degree() for d in opts}
    assert prod==q
    digest=sha256(bytes(int(a) for a in q.coeffs())).hexdigest()
    print(f"p={p} deg(Pi)=150 deg(Q)=120 factors={degrees} Qlc={int(lead)} Q(-1)={int(q(-1))} sha256={digest}")
    return opts


def verify_quadratic(direct):
    p=19
    K=fmpz_mod_poly_ctx(p)
    U=K([2,18,1])
    assert U.is_monic() and U.is_irreducible()
    F2=fq_default_ctx(modulus=U,var="u",fq_type="FQ_NMOD")
    R2=fq_default_poly_ctx(F2)
    t=14+4*F2.gen()
    assert t**2+6*t+18==0 and t**p!=t and t!=-1
    w=[a+t*b for a,b in zip(J7,J6+[0])]
    fs=R2(w).factor()[1]
    degrees=sorted(f.degree() for f,e in fs)
    assert all(e==1 for _,e in fs) and sum(degrees)==7
    m=2*lcm(*degrees)
    F=fq_default_ctx(p,m,var="z",fq_type="FQ_NMOD")
    R=fq_default_poly_ctx(F)
    u=split(R,[2,18,1],False)[0]
    t=14+4*u
    w=[a+t*b for a,b in zip(J7,J6+[0])]
    roots=split(R,w,False)
    assert all(r!=0 for r in roots)
    jets=[FirstOrder(r,-ev(J6,r)/ev_derivative(w,r)) for r in roots]
    T=FirstOrder(t,1)
    pi,factors=norm(T,jets,p,direct)
    assert pi.x==0 and pi.dx!=0
    assert sum(d.x==0 for d in factors)==1
    q=pi/(T+1)**30
    assert q.x==0 and q.dx!=0
    slope=[(a,b) for a in range(p) for b in range(p) if a+b*u==q.dx]
    assert len(slope)==1
    print(f"p=19 t=14+4u, u^2-u+2=0: squarefree W, factor degrees={degrees}, one vanishing role, Q'={slope[0]}")


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    direct=bool(sys.argv[1:])
    integer_identities()
    a=verify_prime(167,[5,6,28,28,53],direct)
    b=verify_prime(179,[4,116],direct)
    assert a&b=={0,120}
    verify_quadratic(direct)
    print("Non-Lobatto comparison norm quotient is irreducible and squarefree over Q.")
