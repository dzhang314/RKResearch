"""Exact rational/modular arithmetic for genuine first-two early-pair tests."""
from math import comb, isqrt
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
if mode=="fast":
    from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
def nzval(a):return a!=0

def trim(a):
    a=list(a)
    while a and a[-1]==0: a.pop()
    return a
def mul(a,b):
    if not a or not b:return []
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):z[i+j]+=x*y
    return trim(z)
def add(a,b,m=1):
    c=[0]*max(len(a),len(b))
    for i,x in enumerate(a):c[i]+=x
    for i,x in enumerate(b):c[i]+=m*x
    return trim(c)
def zz(a,p):return trim([x%p for x in a])
def idiv(a,b,p):
    a=zz(a,p);assert b
    h=pow(b[-1]%p,-1,p)
    q=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        k=len(a)-len(b);c=a[-1]*h%p;q[k]=c
        for j,x in enumerate(b):a[k+j]=(a[k+j]-c*x)%p
        a=trim(a)
    return trim(q),a
def igcd(a,b,p):
    while b:a,b=b,idiv(a,b,p)[1]
    return a
def ev_int(poly,x,p):
    z=0
    for c in reversed(poly):z=(z*x+c)%p
    return z
class Field:
    def __init__(self,p,f):self.p=p;self.f=tuple(f)
    def __call__(self,v):
        if isinstance(v,Elem):
            assert v.K is self
            return v
        return Elem(self,[v] if isinstance(v,int) else v)
    def gen(self):return self([0,1])
class Elem:
    def __init__(self,K,a):self.K=K;self.a=tuple(idiv(list(a),K.f,K.p)[1])
    def __bool__(self):return bool(self.a)
    def __int__(self):
        assert len(self.a)<=1
        return self.a[0] if self.a else 0
    def __eq__(self,o):return self.a==self.K(o).a
    def __neg__(self):return self.K([-x for x in self.a])
    def __add__(self,o):return self.K(add(self.a,self.K(o).a))
    __radd__=__add__
    def __sub__(self,o):return self.K(add(self.a,self.K(o).a,-1))
    def __rsub__(self,o):return self.K(o)-self
    def __mul__(self,o):return self.K(mul(self.a,self.K(o).a))
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        a,z=self,self.K(1)
        while n:
            if n%2:z=z*a
            n//=2
            if n:a=a*a
        return z
    def __truediv__(self,o):
        b=self.K(o);assert b
        if len(b.a)==1:return self*pow(b.a[0],-1,self.K.p)
        bi=b**(self.K.p**(len(self.K.f)-1)-2)
        assert b*bi==1
        return self*bi
    def __rtruediv__(self,o):return self.K(o)/self
def make(p,f):
    return fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(f))) if mode=="fast" else Field(p,f)

def divfield(a,b,K):
    a=trim(a);b=trim(b)
    assert b
    q=[K(0)]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        j=len(a)-len(b); m=a[-1]/b[-1]; q[j]=m
        for k,v in enumerate(b):a[j+k]=a[j+k]-m*v
        a=trim(a)
    return trim(q),a
def factor_base(poly,p):
    poly=zz(poly,p);assert poly
    if mode=="fast":
        z=fmpz_mod_poly_ctx(p)(poly)
        return [([int(x) for x in f.coeffs()],n) for f,n in z.factor()[1]]
    assert len(poly)<=4
    out=[]
    for x in range(p):
        if ev_int(poly,x,p):continue
        f=[(-x)%p,1]
        k=0
        while len(poly)>1:
            q,r=idiv(poly,f,p)
            if r:break
            poly=q;k+=1
        assert k
        out.append((f,k))
    if len(poly)>1:
        a=pow(poly[-1],-1,p)
        out.append(([c*a%p for c in poly],1))
    return out
def prove_factors(poly,fs,p):
    poly=zz(poly,p)
    assert len(poly)==sum(len(f)-1 for f in fs)+1
    assert len({tuple(f) for f in fs})==len(fs)
    r=[poly[-1]]
    for f in fs:
        n=len(f)-1
        assert f[-1]==1 and n>0
        r=zz(mul(r,f),p)
        if mode=="fast":
            assert fmpz_mod_poly_ctx(p)(list(f)).is_irreducible()
        else:
            K=Field(p,f); x=K.gen(); xp=x
            for j in range(1,n+1):
                xp=xp**p
                if j<=n//2:assert len(igcd(list(f),list((xp-x).a),p))==1
            assert xp==x
    assert r==poly

DCO=tuple(((-1)**(7+k)*k*comb(7,k)*comb(7+k,k))//56 for k in range(1,8))
assert DCO==(1,-27,225,-825,1485,-1287,429)
H3=[-5,6,-4,1]
Xroots=(101,24,10)
def sc(p,f):return [f*a for a in p]
def pv(a,x,K):
    if mode=="direct":return sum((c*x**i for i,c in enumerate(a)),K(0))
    return mul_at(a,x,K)
def mul_at(a,x,K):
    t=K(0)
    for c in reversed(a):t=t*x+c
    return t
def poly(K,*rt):
    q=[K(1)]
    for r in rt:q=mul(q,[-r,K(1)])
    return q
def inta(K,q):return [K(0)]+[v/(i+1) for i,v in enumerate(q)]
def linterp(K,z,w):
    assert all(a!=b for i,a in enumerate(z) for b in z[i+1:])
    q=[]
    if mode=="fast":
        for i,a in enumerate(z):
            l=poly(K,*(b for j,b in enumerate(z) if j!=i))
            q=add(q,sc(l,w[i]/pv(l,a,K)))
    else:
        l=[K(1)]
        for a,v in zip(z,w,strict=True):
            q=add(q,sc(l,(v-pv(q,a,K))/pv(l,a,K)))
            l=mul(l,[-a,K(1)])
    assert all(pv(q,a,K)==v for a,v in zip(z,w,strict=True))
    return q
def profile(K,x):
    y=(2*x*x-x+5)/5; V=(-306*x*x+917*x-585)/625;K0=(431*x*x-669*x+745)/575
    W=[-x+5,(-x*x+7*x-15)/2,(x*x-5*x+7)/2]
    N=sc([6992*x*x-11868*x+15640,-6133*x*x+10989*x-14295,1441*x*x-2801*x+3255],-K(1)/1150)
    assert nzval(V) and nzval(K0)
    return y,V,K0,W,N
def early_delta(K,x,u,zero):
    o,n=K(0),K(1)
    y,V,k,W,N=profile(K,x)
    Wu,Nu=pv(W,u,K),pv(N,u,K)
    assert nzval(Wu) and (Nu==0)==zero
    Q=add(sc(N,Wu),sc(W,-Nu))
    assert len(Q)==3 and pv(Q,u,K)==0
    v=-Q[1]/Q[2]-u
    assert pv(Q,v,K)==0 and nzval(pv(W,v,K))
    z=[o,n,x,y,u,v]
    assert all(a!=b for i,a in enumerate(z) for b in z[i+1:])
    p3=poly(K,o,n,x);p4=poly(K,o,n,x,y);p5=poly(K,o,n,x,y,u)
    L=inta(K,p3);K4=inta(K,[o]+p4)
    J5=inta(K,p5);K5=inta(K,[o]+p5)
    e=pv(L,n,K)
    psi=linterp(K,[n,x,y],[pv(K4,n,K)/e,Nu/Wu,pv(K4,y,K)/(e*V)])
    k0=6*(x-1)**2/(5*(x-2)*(2*x-1))
    chi2=add(psi,[u*k0*x,-u*k0])
    w=[pv(K5,n,K)/e,o if zero else pv(K5,x,K)/(e*(k*Wu/Nu)),
       pv(K5,y,K)/(e*V),pv(K5,u,K)/(e*u*u*Wu)]
    chi3=linterp(K,[n,x,y,u],w)
    delta=pv(chi2,v,K)*pv(K5,v,K)-pv(chi3,v,K)*pv(J5,v,K)
    return v,delta
