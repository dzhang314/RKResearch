"""Exact D48 double-old-contact clock exclusion with no placement selected."""
from fractions import Fraction
from flint import nmod_poly, fmpz_poly, fmpz
import argparse
from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
from math import isqrt
from hashlib import sha256
P=argparse.ArgumentParser()
P.add_argument('physical',type=Path)
P.add_argument('--place',type=int,nargs='+',help='prime followed by ascending monic modulus coefficients')
P.add_argument('--factor',type=int,choices=[48],default=48)
P.add_argument('--primes',type=int,nargs='+',default=[103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211])
a=P.parse_args()
if a.place is None:a.place=[103,44,1]
assert sha256(a.physical.read_bytes()).hexdigest()=='4ce259ceb8732cb903d3d3ac239ad4788092062e9165a91f1af75653e3ff1264'
g=fmpz_poly([fmpz(v) for v in a.physical.read_text().splitlines()])
facs=g.factor()[1]
assert sorted((f.degree(),m) for f,m in facs)==[(48,1)]
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**j*e*det([[v for k,v in enumerate(row) if k!=j] for row in M[1:]])
               for j,e in enumerate(M[0]))
def Ext(conf,base):
    n=len(conf)
    class E:
        def __init__(self,v):self.v=v
        @staticmethod
        def c(t):return t if isinstance(t,E) else E([base(t)]+[base(0)]*(n-1))
        @staticmethod
        def gen():return E([base(0),base(1)]+[base(0)]*(n-2))
        def __add__(self,t):return E([a+b for a,b in zip(self.v,E.c(t).v)])
        __radd__=__add__
        def __neg__(self):return E([-a for a in self.v])
        def __sub__(self,t):return self+-E.c(t)
        def __rsub__(self,t):return E.c(t)+-self
        def __mul__(self,t):
            w=E.c(t).v
            if not any(w[j]!=0 for j in range(1,n)):return E([v*w[0] for v in self.v])
            if not any(self.v[j]!=0 for j in range(1,n)):return E([self.v[0]*v for v in w])
            arr=[base(0)]*(2*n-1)
            for i,v in enumerate(self.v):
                if v==0:continue
                for j,b in enumerate(w):
                    if b!=0:arr[i+j]+=v*b
            for i in range(2*n-2,n-1,-1):
                if arr[i]!=0:
                    for j in range(n):
                        if conf[j]!=0:arr[i-n+j]-=arr[i]*conf[j]
            return E(arr[:n])
        __rmul__=__mul__
        def __pow__(self,k):
            s=E.c(1);v=self
            while k:
                if k&1:s*=v
                k//=2
                if k:v*=v
            return s
        def __eq__(self,v):return self.v==E.c(v).v
        def matr(self):return list(zip(*[(self*E.gen()**j).v for j in range(n)]))
        def adj(self):
            m=self.matr()
            co=[(-1)**j*det([[v for k,v in enumerate(row) if k!=j] for row in m[1:]]) for j in range(n)]
            return E(co),sum(x*y for x,y in zip(m[0],co))
        def norm(self):return det(self.matr())
        def inv(self):
            u,d=self.adj()
            v=u*E.c(d.inv())
            assert self*v==1
            return v
        def __truediv__(self,t):return self*E.c(t).inv()
    return E
def ev(co,r,cast):
    out=cast(co[-1])
    for c in reversed(co[:-1]):out=out*r+cast(c)
    return out
def divlin(co,r):
    v=co[:]
    for k in range(len(v)-1,0,-1):v[k-1]+=r*v[k]
    return v[1:]
def res_terms(n,m):
    M=[[0]*(n+m) for _ in range(n+m)]
    for row in range(m):
        for i in range(n+1):M[row][row+n-i]=i+1
    for row in range(n):
        for i in range(m+1):M[row+m][row+m-i]=n+i+2
    ex=Counter()
    for pp in permutations(range(n+m)):
        if not all(M[i][j] for i,j in enumerate(pp)):continue
        h=[0]*(n+m+2)
        for i,j in enumerate(pp):h[M[i][j]-1]+=1
        ex[tuple(h)]+=(-1)**sum(pp[i]>pp[j] for i in range(n+m) for j in range(i+1,n+m))
    return {k:v for k,v in ex.items() if v}
TERMS=res_terms(3,2)
def res(c,d,F):
    powers=[[v**j for j in range(4)] for v in list(c)+list(d)]
    s=F(0)
    for ex,k in TERMS.items():
        t=F(k)
        for i,j in enumerate(ex):
            if j:t*=powers[i][j]
        s+=t
    return s
def J4(x):return 42*x**4-84*x**3+56*x*x-14*x+1
def J5(x):return (2*x-1)*(66*x**4-132*x**3+84*x*x-18*x+1)
def context(prime,mod):
    if mod.degree()==1:
        zval=(-int(mod[0]))%prime
        class B:
            def __init__(self,v):
                if isinstance(v,B):self.n=v.n
                else:
                    u=Fraction(v);self.n=u.numerator*pow(u.denominator,-1,prime)%prime
            def __add__(self,v):return B(self.n+B(v).n)
            __radd__=__add__
            def __neg__(self):return B(-self.n)
            def __sub__(self,v):return self+-B(v)
            def __rsub__(self,v):return B(v)+-self
            def __mul__(self,v):return B(self.n*B(v).n)
            __rmul__=__mul__
            def __pow__(self,k):return B(pow(self.n,k,prime))
            def __truediv__(self,v):return self*B(v).inv()
            def inv(self):
                if self.n==0:raise ValueError('nonunit residue')
                return B(pow(self.n,-1,prime))
            def __eq__(self,v):return self.n==B(v).n
            def __str__(self):return str(self.n)
        return B,B(zval)
    class B:
        def __init__(self,v):
            if isinstance(v,B):self.n=v.n
            elif isinstance(v,nmod_poly):self.n=v%mod
            else:
                u=Fraction(v);self.n=nmod_poly([u.numerator*pow(u.denominator,-1,prime)%prime],prime)
        def __add__(self,v):return B(self.n+B(v).n)
        __radd__=__add__
        def __neg__(self):return B(-self.n)
        def __sub__(self,v):return self+-B(v)
        def __rsub__(self,v):return B(v)+-self
        def __mul__(self,v):return B(self.n*B(v).n)
        __rmul__=__mul__
        def __pow__(self,k):return B(self.n.pow_mod(k,mod))
        def __truediv__(self,v):return self*B(v).inv()
        def inv(self):
            h,j,_=self.n.xgcd(mod)
            if h!=1:raise ValueError('nonunit residue')
            return B(j)
        def __eq__(self,v):return self.n==B(v).n
        def __str__(self):return str(self.n)
    return B,B(nmod_poly([0,1],prime))
def recover(v,c,n,K):
    M=list(zip(*v.matr()))
    # A nonzero zeroth cofactor gives both rank at least n-1 and
    # the actual normalized left-kernel row [1,x,...,x^(n-1)].
    for rows in combinations(range(n),n-1):
        L=[M[i] for i in rows]
        cof=[(-1)**i*det([[w for k,w in enumerate(rr) if k!=i] for rr in L]) for i in range(n)]
        if cof[0]==0:continue
        t=cof[1]/cof[0]
        assert ev(c+[K(1)],t,K)==0
        assert ev(v.v,t,K)==0
        return t,rows
    raise ValueError('cofactor rank loss '+str(n))
def run(prime,mod,d):
    assert prime>11 and all(prime%i for i in range(2,1+isqrt(prime)))
    B,z=context(prime,mod); z.inv()
    j4=[1,-14,56,-84,42]
    # Use product coefficient check, not a hardcoded Jacobi convention.
    h0=[1,-18,84,-132,66];j5=[(2*h0[i-1] if i>0 else 0)-(h0[i] if i<5 else 0) for i in range(6)]
    hz=[(J4(z)*j5[i]-(J5(z)*j4[i] if i<5 else B(0)))*z**i for i in range(6)]
    assert sum(hz)==0
    hh=[j/hz[5] for j in divlin(hz,B(1))]
    def Sc(x,K):
        return divlin([K(t) for t in hh],x)
    def pc(S,K):return [-K(9)*S[0],(K(6)*S[1]-K(9)*S[0])/2,(S[1]-K(3)*S[2]-S[0])/2]
    def cols(sh,K):
        hc=[K(0),K(1),-14*K(z),56*K(z)**2,-84*K(z)**3,42*K(z)**4,K(0)]
        dc=[K(0)]*7
        for i,v in enumerate(sh):
            dc[i+2]+=K(v)/(i+2)
            dc[i+3]-=K(v)/(i+3)
        return hc,dc
    def gate(sh,K):
        S=Ext(sh[:3],K);x=S.gen();O=S.c
        hc,dc=cols(sh,K)
        a0=ev(hc,x,O).v; b0=ev(dc,x,O).v
        w=lambda i,j:O(a0[i]*b0[j]-b0[i]*a0[j])
        return w(0,1)-w(0,2)*(O(sh[2])+x)+w(1,2)*(O(sh[1])+O(sh[2])*x+x*x)
    QA=Ext(hh[:4],B);A=QA.c;aa=QA.gen()
    ss=Sc(aa,A)
    gg=gate(ss,A).norm()
    aa,ar=recover(gg,hh[:4],4,B)
    sh=Sc(aa,B)
    og=gate(sh,B)
    xi,xr=recover(og,sh[:3],3,B)
    aa.inv(); xi.inv(); (xi-1).inv()
    w=divlin(sh,xi)
    assert ev(sh,xi,B)==0 and w[-1]==1
    Q2=Ext(w[:2],B);q=Q2.gen();K=Q2.c
    hc,dc=cols(sh,B)
    EH=ev(hc,q,K)
    ep=(ev(dc,q,K)/EH).v
    assert ep[1]==0
    epsilon=ep[0]
    src=[di-epsilon*hi for hi,di in zip(hc,dc)]
    # Quotient and remainder by the two contacted ordinary numbers.
    c=[B(0)]*5
    for i in range(6,1,-1):
        c[i-2]=src[i]
        for j in range(2):
            src[i-2+j]-=src[i]*w[j]
    assert src[:2]==[B(0),B(0)]
    # Cancelling the two contacted roots leaves the other two actual
    # pure samples, fourth and the omitted old number, in a quadratic quotient.
    PP=Ext(pc(sh,B),B);p=PP.gen();F=PP.c
    D=p+6;L=p*p*(F(sh[2])-p)-D*F(sh[0]);H=12*L
    el=3*L-p**3; mu=p*D*F(sh[0]);b0=el-mu
    bm=-mu;bl=el;ds=10*(2*p+3)
    cm=-2*p*bm;cl=(8*p+6)*bm-2*p*bl+p*H;cq=(8*p+6)*bl-p*H
    cs=[cm*(bm-H)+ds*bm*bm,cm*(bl+H)+cl*(bm-H)-ds*(bm*bm-2*bm*bl),
        cl*(bl+H)+cq*(bm-H)-ds*(2*bm*bl-bl*bl),cq*(bl+H)-ds*bl*bl]
    T=Ext([F(xi),-F(1)-F(xi)],F);X=T.gen();U=T.c
    pi=X*(U(D)*X*X+U(p*D)*X+U(p*p));S=ev(sh,X,U)
    WG=U(b0)*pi+U(D*p**3)*S
    V,des=WG.adj()
    v0,v1=(V*ev(c,X,U)).v
    nr=(cs[0]*v1**3-cs[1]*v0*v1**2+cs[2]*v0*v0*v1-cs[3]*v0**3).norm()
    print('degree',d,'place',prime,list(map(int,mod.coeffs())),'row minors',ar,xr,flush=True)
    print('a, omitted old clock, eps =',aa,xi,epsilon,'linear contact against actual first cubic full norm',nr,flush=True)
    return nr!=0
for f,m in facs:
    d=f.degree()
    if a.factor is not None and a.factor!=d:continue
    cand=[]
    if a.place:
        p0,*q=a.place
        mod=nmod_poly(q,p0)
        fr=nmod_poly([int(c%p0) for c in f.coeffs()],p0)
        assert fr.degree()==d and (fr%mod)==0 and mod.factor()[1]==[(mod,1)]
        cand=[(p0,mod)]
    else:
        for p0 in a.primes:
            ff=nmod_poly([int(c%p0) for c in f.coeffs()],p0)
            if ff.degree()!=d:continue
            cand.extend((p0,mod) for mod,ee in ff.factor()[1] if ee==1 and mod.degree()<=2)
    status=False
    for p0,mod in cand:
        print('try',d,p0,list(map(int,mod.coeffs())),flush=True)
        try:status=run(p0,mod,d)
        except (ValueError,ZeroDivisionError) as e:print('failed',str(e),flush=True)
        if status:break
    print('closed by full factor',d,status,flush=True)
