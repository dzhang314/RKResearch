"""Exact arithmetic in the common degree-eight Lobatto splitting field."""
from itertools import permutations
from flint import fmpq_poly as P

W=P([0,1]); mod=P([30625,0,-2689500,0,3314190,0,-1197900,0,131769])
def aspoly(v):
    return v.w if isinstance(v,K) else P(v)
class K:
    __slots__=('w',)
    def __init__(self,v):
        self.w=v if isinstance(v,P) else aspoly(v)
    def __add__(a,b): return K(a.w+aspoly(b)) if isinstance(b,(K,int,P)) else NotImplemented
    __radd__=__add__
    def __neg__(a):return K(-a.w)
    def __sub__(a,b):return K(a.w-aspoly(b)) if isinstance(b,(K,int,P)) else NotImplemented
    def __rsub__(a,b):return K(aspoly(b)-a.w)
    def __mul__(a,b):
        if not isinstance(b,(K,int,P)):return NotImplemented
        f=a.w*aspoly(b)
        return K(f%mod if f.degree()>=8 else f)
    __rmul__=__mul__
    def __truediv__(a,b):
        b=aspoly(b);assert b
        if b.degree()==0:return K(a.w/b[0])
        g,v,_=b.xgcd(mod);assert g==1
        return a*K(v)
    def __rtruediv__(a,b):return K(b)/a
    def inv(a):return 1/a
    def __bool__(a):return bool(a.w)
    def __eq__(a,b):return a.w==aspoly(b)
    def __repr__(a):return repr(a.w)
    def __hash__(a):return hash(repr(a.w))
    def __pow__(a,n):
        assert n>=0
        if n==0:return K(1)
        s=K(1)
        while n:
            if n&1:s=s*a
            n//=2
            if n:a=a*a
        return s
w=K(W)
alpha=(363*w**4+330*w**2+875)/(4356*w**3-9900*w)
beta=(w-alpha)/2
a0=(1+alpha)/2;a1=1-a0;b0=(1+beta)/2;b1=1-b0
roots=[a0,a1,b0,b1,K(1)/2]
assert not 33*alpha**4-30*alpha**2+5 and not alpha**2+beta**2-K(10)/11

def ev(poly,x):
    s=0
    for a in poly[::-1]:s=s*x+a
    return s
def J(poly,x):
    return x*ev([a/(j+1) for j,a in enumerate(poly)],x)
def monic(xs):
    f=[K(1)]
    for x in xs:f=[a-x*b for a,b in zip([0]+f,f+[0])]
    return f

def orbits():
    def transforms(pi):
        for s in [0,1]:
            for f in [0,1]:
                for g in [0,1]:
                    m=[2*s+f,2*s+(1-f),2*(1-s)+g,2*(1-s)+(1-g),4]
                    yield tuple(m[j] for j in pi)
    reps=set(min(transforms(pi)) for pi in permutations(range(5)))
    assert len(reps)==15
    return sorted(reps)
