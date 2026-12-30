"""Exact rational contraction certificates for deletion of each tree condition.
Run with stock Python 3; no floating-point arithmetic or optimizer is used.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
from functools import lru_cache
from math import prod

class I:
    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = Q(lo if hi is None else hi)
        assert self.lo <= self.hi
    @staticmethod
    def coerce(x):
        return x if isinstance(x,I) else I(x)
    def __add__(self,y):
        y=I.coerce(y)
        return I(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self,y):
        return self+-I.coerce(y)
    def __rsub__(self,y):
        return I.coerce(y)+-self
    def __mul__(self,y):
        y=I.coerce(y)
        p=[a*b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I(min(p),max(p))
    __rmul__=__mul__
    def magnitude(self):
        return max(abs(self.lo),abs(self.hi))
    def point(self):
        assert self.lo==self.hi
        return self.lo

class Jet:
    """First derivative interval, twelve active coordinates."""
    n=12
    def __init__(self, v, d=None):
        self.v=I.coerce(v)
        self.d=[I(0)]*self.n if d is None else d
    @staticmethod
    def coerce(x):
        return x if isinstance(x,Jet) else Jet(x)
    def __add__(self,y):
        y=Jet.coerce(y)
        return Jet(self.v+y.v,[a+b for a,b in zip(self.d,y.d)])
    __radd__=__add__
    def __neg__(self):
        return Jet(-self.v,[-a for a in self.d])
    def __sub__(self,y):
        return self+-Jet.coerce(y)
    def __rsub__(self,y):
        return Jet.coerce(y)+-self
    def __mul__(self,y):
        y=Jet.coerce(y)
        return Jet(self.v*y.v,[a*y.v+self.v*b for a,b in zip(self.d,y.d)])
    __rmul__=__mul__

def dot(x,y): return sum(a*b for a,b in zip(x,y))
def extend(t,r):
    for _ in range(r):
        t=(t,)
    return t
def spine(r,j,k):
    return extend(extend((),k)+((),)*j,r)
# Literal trees in the same order as the entries of the moment table.
triples=[(0,0,1),(0,1,1),(0,2,1),(0,3,1),(0,0,2),(0,1,2),
         (0,2,2),(1,1,1),(1,2,1),(1,0,2),(1,1,2),(2,1,1),(2,0,2)]
trees=[spine(*rjk) for rjk in triples]
def size(t):
    return 1+sum(size(u) for u in t)
def factorial(t):
    return size(t)*prod(factorial(u) for u in t)

def reads(z):
    # Ten strictly lower-triangular entries, then b2,b3,b4,b5.
    A=[[Jet(0) for _ in range(5)] for _ in range(5)]
    pos=0
    for i in range(5):
        for j in range(i):
            A[i][j]=z[pos]; pos+=1
    # Normalize b1 without affecting any of the thirteen nonleaf trees.
    b=[1-sum(z[10:]),*z[10:]]
    @lru_cache(None)
    def phi(t):
        branches=[[dot(row,phi(u)) for row in A] for u in t]
        return [prod(branch[i] for branch in branches) for i in range(5)]
    return [dot(b,phi(t)) for t in trees]

def inverse(A):
    m=len(A)
    B=[list(row)+[Q(i==j) for j in range(m)] for i,row in enumerate(A)]
    for j in range(m):
        k=next(k for k in range(j,m) if B[k][j])
        B[j],B[k]=B[k],B[j]
        pivot=B[j][j]
        B[j]=[x/pivot for x in B[j]]
        for k in range(m):
            if k!=j:
                t=B[k][j]
                if t: B[k]=[a-t*b for a,b in zip(B[k],B[j])]
    return [row[m:] for row in B]

names=['Bc','Bc2','Bc3','Bc4','Bv','Bcv','Bc2v','Dc2','Dc3','Dv','Dcv','Nc2','Nv']
targets=[Q(1,factorial(t)) for t in trees]
assert targets==[Q(n,120) for n in [60,40,30,24,20,15,12,10,6,5,3,2,1]]
centers=json.loads(Path(__file__).with_name('minimality-centers.json').read_text())
assert [c['omit'] for c in centers]==names
def check(obj):
    omit=names.index(obj['omit'])
    keep=[i for i in range(13) if i!=omit]
    z=list(map(Q,obj['center']))
    active=obj['active']
    assert len(z)==14 and len(active)==12 and len(set(active))==12 and all(0<=i<14 for i in active)
    def evaluate(rad):
        inp=[Jet(I(x-rad,x+rad) if i in active else I(x),
                 [I(i==k) for k in active]) for i,x in enumerate(z)]
        return reads(inp)
    center=evaluate(Q(0))
    err=[center[i].v.point()-targets[i] for i in keep]
    jac=[[a.point() for a in center[i].d] for i in keep]
    Qinv=inverse(jac)
    assert all(dot(row,col)==Q(i==j)
               for i,row in enumerate(Qinv) for j,col in enumerate(zip(*jac)))
    delta=max(abs(dot(row,err)) for row in Qinv)
    radius=Q(1,10**12)
    box=evaluate(radius)
    J=[box[i].d for i in keep]
    norm=max(sum((I(i==j)-sum(J[k][j]*Qinv[i][k] for k in range(12))).magnitude()
                 for j in range(12)) for i in range(12))
    # Newton map x -> x-Qinv F(x) has induced infinity Lipschitz bound norm.
    assert norm < Q(1,2)
    assert delta+norm*radius < radius
    omitted=box[omit].v-targets[omit]
    assert omitted.lo>0 or omitted.hi<0
    # Rounded-up powers of ten are reported only after exact comparisons.
    assert delta < Q(1,10**18)
    print(f"{obj['omit']:5s}  contraction < 1/2, correction < 10^-18, omitted sign {'+' if omitted.lo>0 else '-'}")
for obj in centers:
    check(obj)
print("13 exact contraction certificates: all single-deletion subsystems have real five-stage solutions.")
