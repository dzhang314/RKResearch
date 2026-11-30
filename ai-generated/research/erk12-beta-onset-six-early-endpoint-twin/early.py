"""Actual polynomial size-six ingress with a physical early endpoint twin."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-onset-six-two-endpoint'))
from arith import *
from ingress import J
from flint import fmpq, fmpq_poly
import sympy as s

CUB=[-52,707,-1512,872]
G=fmpq_poly(CUB)

def cq(v):
    return fmpq(v.numerator,v.denominator) if isinstance(v,Q) else fmpq(v)

class A:
    __slots__=('v',)
    def __init__(self,a=0):
        if isinstance(a,A):self.v=a.v
        elif isinstance(a,fmpq_poly):self.v=a%G
        else:self.v=fmpq_poly([cq(a)])
    def __add__(a,b):return A(a.v+A(b).v)
    __radd__=__add__
    def __neg__(a):return A(-a.v)
    def __sub__(a,b):return a+(-A(b))
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):return A(a.v*A(b).v)
    __rmul__=__mul__
    def inv(a):
        if not a:raise ZeroDivisionError
        f,t,u=a.v.xgcd(G)
        assert len(f)==1 and f[0]
        return A(t/f[0])
    def __truediv__(a,b):return a*A(b).inv()
    def __rtruediv__(a,b):return A(b)*a.inv()
    def __pow__(a,i):
        if i<0:return a.inv()**(-i)
        if not i:return A(1)
        q=a**(i//2)
        return q*q*(a if i%2 else 1)
    def __bool__(a):return bool(a.v)
    def __eq__(a,b):return a.v==A(b).v
    def __repr__(a):return str(a.v)
    def approx(a,d):return sum(float(v)*d**j for j,v in enumerate(a.v.coeffs()))

def rect(u,r,w,verify=True):
    V=[list(map(A,a[:w]))+[A(b)]for a,b in zip(u,r,strict=True)]
    for j in range(w):
        k=next(i for i in range(j,len(V))if V[i][j])
        V[j],V[k]=V[k],V[j]
        p=V[j][j];V[j]=[a/p for a in V[j]]
        for k in range(j+1,len(V)):
            p=V[k][j]
            if p:V[k]=[a-p*b for a,b in zip(V[k],V[j],strict=True)]
    a=[A(0)]*w
    for j in reversed(range(w)):a[j]=V[j][-1]-sum(t*z for t,z in zip(V[j][j+1:-1],a[j+1:]))
    if verify:assert all(dot(a,v[:w])==b for v,b in zip(u,r,strict=True))
    return a

def apply(row,f):return dot(row,f[:len(row)])
k=[0,*J];e=Q(1,2);x=Q(1,4);y=Q(1);d=A(fmpq_poly([0,1]))

def guards():
    X=s.symbols('X')
    P=s.Poly(sum(r*X**i for i,r in enumerate(CUB)),X)
    assert P.is_irreducible
    B=[(8995,8997),(70892,70894),(93505,93507)]
    for l,h in B:
        u,v=Q(l,10**5),Q(h,10**5)
        assert ev(CUB,u)*ev(CUB,v)<0
    R0=nod([0,0,e,e]);R1=mul(R0,[0,-e,1]);c=y
    P=add(xy(R0,ev(deriv(R1),c)),xy(R1,-ev(deriv(R0),c)))
    F=add(xy(P,ev(k,x)),xy(k,-ev(P,x)))
    assert F==xy(mul(nod([0,e,x]),CUB),Q(-1,180224))
    assert ev(F,d)==0 and ev(deriv(P),d)
    assert all(ev(k,A(t))for t in (x,y,d))
    print('Three strictly oriented real cubic roots; exact first-ten lost-primitive ingress and nonzero derivative.',flush=True)

def build():
    guards()
    seed=[[Q(t)*e for t in r.split()]for r in rows]
    b=[Q(t)*e for t in weights.split()]
    assert all(dot(b,v)==e**size(t)/size(t)for t,v in shape(seed,T6).items())
    seed.append(b)
    for c in (x,y):
        F5=shape(seed,T5);b=[c**size(t)/size(t)for t in F5]
        a,p=exact_solve(list(F5.values()),b,len(seed))
        assert all(p) and all(dot(a,f)==v for f,v in zip(F5.values(),b,strict=True))
        seed.append(a)
    D=shape(seed,T6)
    eta={t:(x**size(t)/size(t)-apply(seed[8],v))/ev(k,x)for t,v in D.items()}
    beta={t:(y**size(t)/size(t)-apply(seed[9],v))-eta[t]*ev(k,y)for t,v in D.items()}
    assert all(not (eta[t] or beta[t])for t in T5)
    assert any(eta[t]*beta[u]-eta[u]*beta[t] for t in D for u in D)
    # Exact real antiderivative input compatibility proved by guards().
    lower=[list(map(A,r))for r in seed]
    target=lambda t,c:c**size(t)/size(t)-A(eta[t])*ev(list(map(A,k)),c)
    FF=shape(lower,T6)
    lower.append(rect(list(FF.values()),[target(t,d)for t in FF],10))
    F6=shape(lower,T6)
    rect(list(F6.values()),[A(0)]*len(F6),11,False)
    def receiver(c):
        return rect(list(F6.values()),[target(t,A(c))for t in F6],11)
    for i,c in zip([0,7,8,10],[0,e,x,d],strict=True):
        assert receiver(c)==lower[i]+[A(0)]*(11-i)
    print('Full true V6 ingress rank 11; common polynomial k and independent literal early endpoint defect.',flush=True)
    return lower,receiver,eta,beta
if __name__=='__main__':build()
