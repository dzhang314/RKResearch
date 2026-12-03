"""Small independent sparse rational-polynomial engine; no external dependencies."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

n=4
zero=(0,)*n
one={zero:F(1)}
variables=tuple(tuple(int(i==j) for i in range(n)) for j in range(n))
def padd(a,b):
    c=dict(a)
    for k,v in b.items():
        t=c.get(k,F(0))+v
        if t: c[k]=t
        elif k in c: del c[k]
    return c
def pscale(a,c):
    return {k:c*v for k,v in a.items()} if c else {}
def pmul(a,b):
    if not a or not b: return {}
    if len(a)==1:
        i,c=next(iter(a.items()))
        if i==zero: return pscale(b,c)
        return {tuple(x+y for x,y in zip(i,j)):c*v for j,v in b.items()}
    if len(b)==1: return pmul(b,a)
    c={}
    for i,p in a.items():
        for j,q in b.items():
            k=tuple(x+y for x,y in zip(i,j))
            z=c.get(k,F(0))+p*q
            if z: c[k]=z
            elif k in c: del c[k]
    return c
def key(a): return tuple(sorted(a.items()))
@lru_cache(maxsize=None)
def kpwr(k,m):
    d=one
    for _ in range(m): d=pmul(d,dict(k))
    return d
def expand_factors(q):
    a=one
    for b,m in q.items():
        if m: a=pmul(a,kpwr(b,m))
    return a
def decomp(a):
    assert a
    amin=tuple(min(k[i] for k in a) for i in range(n))
    reduced={tuple(u-v for u,v in zip(k,amin)):c for k,c in a.items()}
    c=reduced[min(reduced)]
    d={key({z:F(1)}):m for z,m in zip(variables,amin) if m}
    if reduced!={zero:c}:
        k=key(pscale(reduced,1/c))
        d[k]=d.get(k,0)+1
    return c,d
def qadd(a,b):
    d=a.copy()
    for k,m in b.items(): d[k]=d.get(k,0)+m
    return d
def qrem(a,b):
    return {k:m-b.get(k,0) for k,m in a.items() if m>b.get(k,0)}
class R:
    def __init__(self,u=0,d=None):
        self.p=u if isinstance(u,dict) else ({zero:F(u)} if u else {})
        self.d={} if d is None or not self.p else d
    def __add__(a,b):
        b=b if isinstance(b,R) else R(b)
        if not a.p: return b
        if not b.p: return a
        if a.d==b.d: return R(padd(a.p,b.p),a.d)
        l={k:max(a.d.get(k,0),b.d.get(k,0)) for k in a.d.keys() | b.d.keys()}
        return R(padd(pmul(a.p,expand_factors(qrem(l,a.d))),pmul(b.p,expand_factors(qrem(l,b.d)))),l)
    __radd__=__add__
    def __neg__(a): return R(pscale(a.p,-1),a.d)
    def __sub__(a,b): return a+-b
    def __rsub__(a,b): return -a+b
    def __mul__(a,b):
        b=b if isinstance(b,R) else R(b)
        return R(pmul(a.p,b.p),qadd(a.d,b.d))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=b if isinstance(b,R) else R(b)
        c,d=decomp(b.p)
        l=qadd(a.d,d)
        return R(pscale(pmul(a.p,expand_factors(qrem(b.d,l))),1/c),qrem(l,b.d))
    def __rtruediv__(a,b): return R(b)/a
    def __pow__(a,m):
        if m<0: return (1/a)**(-m)
        r=R(1)
        for _ in range(m): r=r*a
        return r

def var(i): return R({variables[i]:F(1)})
def equiv(a,b,modquad=False):
    c=a-b
    p=c.p if isinstance(c,R) else R(c).p
    if not modquad: return not p
    # Euclidean remainder in x at x^2-3x+1. Variables are (s,x,y,r).
    z={}
    for k,v in p.items():
        a0,a1=F(1),F(0)
        for _ in range(k[1]): a0,a1=-a1,a0+3*a1
        for j,t in enumerate((a0,a1)):
            if t:
                u=(k[0],j,k[2],k[3])
                z[u]=z.get(u,F(0))+v*t
    return not any(z.values())
