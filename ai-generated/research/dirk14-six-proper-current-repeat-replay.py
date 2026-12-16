#!/usr/bin/env python3
"""Six-proper current-repeat guards and exact local square-form signs.

Shares the finite-field helpers of dirk14-external-clock-replay.py.
"""
from itertools import permutations
from pathlib import Path
from runpy import run_path

from fractions import Fraction as F
from math import prod

class I:
    def __init__(self,a,b=None):
        if isinstance(a,I):self.a,self.b=a.a,a.b
        else:self.a,self.b=F(a),F(a) if b is None else F(b)
    def __add__(x,y):
        y=I(y)
        return I(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x):return I(-x.b,-x.a)
    def __sub__(x,y):return x+-I(y)
    def __rsub__(x,y):return I(y)+-x
    def __mul__(x,y):
        y=I(y);V=[u*v for u in (x.a,x.b) for v in (y.a,y.b)]
        return I(min(V),max(V))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=I(y);assert y.a*y.b>0
        return x*I(1/y.b,1/y.a)
    def __rtruediv__(x,y):return I(y)/x
    def __pow__(x,j):
        assert j>=0
        return prod([x]*j)
    def lohi(x): return float(x.a),float(x.b)

def ev(F,x):
    y=0
    for f in reversed(F):y=x*y+f
    return y
D=[1,-27,225,-825,1485,-1287,429]
def isolate(a,b):
    a,b=F(a,1000),F(b,1000);s,t=ev(D,a),ev(D,b);assert s*t<0
    for j in range(100):
        m=(a+b)/2;v=ev(D,m);assert v
        if v*s>0:a=m;s=v
        else:b=m;t=v
    return I(a,b)
S=[isolate(a,b) for a,b in [(64,65),(204,205),(395,396),(604,605),(795,796),(935,936)]]
def hull(T):
    f=[1]
    for x in T:f=[(f[j-1] if j else 0)-x*(f[j] if j<len(f) else 0) for j in range(len(f)+1)]
    return f
def intat(f,x):return x*ev([v/(i+1) if isinstance(v,I) else F(v,i+1) for i,v in enumerate(f)],x)
tor=[]
for j,a in enumerate(S):
    W={i:intat(hull([0,*[y for k,y in enumerate(S) if i!=k]]),a)/
       (x*prod(x-y for k,y in enumerate(S) if k!=i)) for i,x in enumerate(S)}
    H=[sum(x**k/(W[i]*prod(x-y for j,y in enumerate(S) if i!=j)**2)
           for i,x in enumerate(S)) for k in range(3)]
    det=H[0]*H[2]-H[1]**2
    tor.append(det.lohi())
    if j in (3,4):
        assert det.b<0
    else:
        assert det.a>0 and H[0].a*H[0].b>0
    if j==4:assert F(-211_000_000_000)<det.a<det.b<F(-210_000_000_000)
print("local cubic-square form: definite, definite, definite, indefinite, indefinite, definite")

helpers=run_path(str(Path(__file__).with_name("dirk14-external-clock-replay.py")))["helpers"]
for p,S,want in (
    (1237,[184,435,507,731,803,1054],[33,104,397,570,1028,939,244]),
    (100279,[26138,39768,49844,50436,60512,74142],
     [21935,65546,98588,71068,38212,10991,56018]),
):
    inv,hull,ev,card,J,det,_,_=helpers(p,S)
    stats=[1]*7
    mu=lambda k:inv((k+2)*(k+3))
    Gram=[[mu(i+j) for j in range(5)] for i in range(5)]
    idet=inv(det(Gram))
    Q5=[0,*[det([[-mu(i+5) if j==k else v for j,v in enumerate(row)]
                  for i,row in enumerate(Gram)])*idet%p for k in range(5)],1]
    for a in S:
        D=[x for x in S if x!=a]
        W={x:J(card([0,*S],x),a) for x in S}
        assert all(W.values())
        PD=lambda x,U:prod(x-y for y in U if y!=x)%p
        c=[sum(x**j*inv(W[x]*PD(x,[0,*S])*PD(x,D)) for x in D)%p for j in range(3)]
        q=sum(inv(W[x]*PD(x,D)**2) for x in D)%p
        P=lambda x:x*(35*x**3-60*a*x*x+30*a*a*x-4*a**3)%p
        R=[sum(card(S,x)[j]*W[x]*PD(x,S)*P(x) for x in S)%p for j in range(6)]
        assert not any(R[3:])
        h=[sum(x**j*inv(W[x]*PD(x,S)**2) for x in S)%p for j in range(3)]
        F2=[R[2],-R[1],R[0]]
        G2=[h[0],2*h[1],h[2]]
        k=det([F2+[0],[0]+F2,G2+[0],[0]+G2])%p
        H=hull([0,*D])
        int2=a*a*ev([y*inv((j+1)*(j+2))%p for j,y in enumerate(H)],a)%p
        vals=[prod(W.values()),c[0]*c[2]-c[1]**2,q,k,ev(Q5,a),int2]
        assert all(z%p for z in vals),(p,a,vals)
        stats=[x*y%p for x,y in zip(stats[:6],vals)]+[stats[6]]
        for t in D:
            U=[x for x in D if x!=t]
            L=[sum(x**j*inv(W[x]*PD(x,S)*x*PD(x,U)) for x in U)%p for j in range(2)]
            z=(h[0]*L[1]**2-2*h[1]*L[0]*L[1]+h[2]*L[0]**2)%p
            assert z,(p,a,t)
            stats[6]=stats[6]*z%p
    assert stats==want
    print("six-proper current repeat:",p,[6,6,6,6,6,6,30],stats)
