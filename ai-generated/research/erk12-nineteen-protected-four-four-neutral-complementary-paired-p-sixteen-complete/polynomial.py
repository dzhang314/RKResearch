"""Polynomials over the Lobatto field and rational combinations of named guards.

No denominator is introduced apart from field constants and the listed guards.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import prod
from lobatto import K,ev

class P0:
    __slots__=('c',)
    def __init__(self,v=0):
        if isinstance(v,P0):self.c=v.c;return
        t=list(v) if isinstance(v,(list,tuple)) else [v]
        t=[i if isinstance(i,K) else K(i) for i in t]
        while t and not t[-1]:t.pop()
        self.c=tuple(t)
    def __bool__(self):return bool(self.c)
    def __len__(self):return len(self.c)
    def __add__(a,b):
        b=P0(b);n=len(a);m=len(b);k=min(n,m)
        return P0([a.c[i]+b.c[i] for i in range(k)]+list(a.c[k:])+list(b.c[k:]))
    __radd__=__add__
    def __neg__(a):return P0([-e for e in a.c])
    def __sub__(a,b):return a+-P0(b)
    def __rsub__(a,b):return P0(b)+-a
    def __mul__(a,b):
        b=P0(b)
        if not a or not b:return ZERO
        g=[K(0)]*(len(a)+len(b)-1)
        for i,v in enumerate(a.c):
            if v:
                for j,u in enumerate(b.c):
                    if u:g[i+j]+=v*u
        return P0(g)
    __rmul__=__mul__
    def __truediv__(a,b):
        return a * (1/b if isinstance(b,K) else K(1)/b)
    def div(a,b):
        assert b
        r=list(a.c);s=[K(0)]*max(0,len(a)-len(b)+1)
        i0=1/b.c[-1]
        while len(r)>=len(b):
            k=len(r)-len(b);u=r[-1]*i0;s[k]=u
            for i,v in enumerate(b.c):r[i+k]-=v*u
            while r and not r[-1]:r.pop()
        return P0(s),P0(r)
    def gcd(a,b):
        while b:a,b=b,a.div(b)[1]
        return a/a.c[-1] if a else a
    def __eq__(a,b):return a.c==P0(b).c
    def __pow__(a,n):
        assert n>=0
        return prod([a]*n,start=ONE)
    def __call__(a,x):return ev(a.c,K(x))
    def degree(a):return len(a)-1
    def __repr__(a):return str(a.c)
ZERO=P0(0);ONE=P0(1);T=P0([0,1])

class R:
    __slots__=('n','d')
    factors={}
    @staticmethod
    @lru_cache(maxsize=None)
    def pp(name,n):return R.factors[name]**n
    def __init__(self,n=0,d=None):
        if isinstance(n,R):
            assert d is None
            self.n=n.n;self.d=n.d
        else:
            self.n=P0(n);self.d=(d if isinstance(d,Counter) else Counter(d)) if self.n else Counter()
    @staticmethod
    def of(n,k):
        return R(n,Counter([k] if isinstance(k,str) else k))
    def __neg__(a):return R(-a.n,a.d)
    def __add__(a,b):
        b=R(b)
        if not a:return b
        if not b:return a
        d=a.d|b.d
        return R(a.cleared(d)+b.cleared(d),d)
    __radd__=__add__
    def __sub__(a,b):return a+-R(b)
    def __rsub__(a,b):return R(b)+-a
    def __mul__(a,b):
        b=R(b)
        return R(a.n*b.n,a.d+b.d)
    __rmul__=__mul__
    def __truediv__(a,b):return R(a.n/b,a.d)
    def __pow__(a,n):return prod([a]*n,start=R(1))
    def cleared(a,d):
        assert all(d[k]>=v for k,v in a.d.items())
        return prod([a.n]+[R.pp(k,v) for k,v in (d-a.d).items()],start=ONE)
    def __bool__(a):return bool(a.n)

def degdrop(a,guards):
    if not a:return a
    for l in guards:
        while len(l)>1 and len(a)>1:
            g=a.gcd(l)
            if len(g)<=1:break
            a,z=a.div(g);assert not z
    return a

def det3(A):
    a,b,c=A
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def det4(M):
    a,b,c,d=M
    ret=ZERO
    for i,j in combinations(range(4),2):
        k,l=(n for n in range(4) if n not in (i,j))
        h=(a[i]*b[j]-a[j]*b[i])*(c[k]*d[l]-c[l]*d[k])
        ret+=h if (i+j)%2 else -h
    return ret

def det2(A):
    a,b=A
    return a[0]*b[1]-a[1]*b[0]
