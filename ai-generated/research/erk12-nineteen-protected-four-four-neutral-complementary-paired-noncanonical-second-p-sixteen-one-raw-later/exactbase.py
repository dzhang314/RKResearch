"""Exact guarded arithmetic in K[T,U]; M is the indeterminate U."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete"))
from lobatto import K,roots,monic,J,ev,orbits
from flint import fmpq_mpoly_ctx,nmod_poly,fmpq_poly
from collections import Counter
from functools import lru_cache,reduce
from math import isqrt,prod
from itertools import combinations
import sys
ctx=fmpq_mpoly_ctx.get(('T','M','w'),'lex')
T,M,w=ctx.gens()
ONE=ctx.constant(1);ZERO=ctx.constant(0)
MIN=131769*w**8-1197900*w**6+3314190*w**4-2689500*w**2+30625
def rem(f):return f%MIN if f and f.degrees()[2]>=8 else f
@lru_cache(maxsize=8192)
def sp(a):return ctx.from_dict({(0,0,i):c for i,c in enumerate(a.w) if c})
def poly(a):return ctx.constant(a) if isinstance(a,int) else (sp(a) if isinstance(a,K) else a)
def lead(f):
    ds={}
    for (i,j,k),c in f.terms():
        if ds and (i,j)!=lm:break
        lm=(i,j);ds[k]=c
    return lm,K(fmpq_poly([ds.get(i,0) for i in range(max(ds)+1)]))
def trydiv(f,g):
    if not f:return ZERO
    df=f.degrees();dg=g.degrees()
    if df[0]<dg[0] or df[1]<dg[1]:return None
    q,r=divmod(f,g)
    return None if rem(r) else rem(q)
G=[];keymap={}
@lru_cache(maxsize=None)
def powG(i,k):return rem(G[i]**k)
def qunit(s):return sp(s)
def en(f):
    (lt,c)=lead(f); d=Counter()
    if lt==(0,0):return c,d
    f=rem(f*sp(1/c))
    for i,g in enumerate(G):
        while (v:=trydiv(f,g)) is not None:
            d[i]+=1;f=v
            if f==ONE:return c,d
    if f!=ONE:
        assert lead(f)[1]==K(1)
        k=str(f)
        if k not in keymap:
            keymap[k]=len(G);G.append(f)
        d[keymap[k]]+=1
    return c,d
class Q:
    __slots__=('n','d')
    def __init__(self,n=0,d=None):
        if isinstance(n,Q):self.n,self.d=n.n,n.d;return
        n=rem(poly(n)); self.d=Counter(d or {}) if n else Counter()
        for i in tuple(self.d):
            while self.d[i] and (v:=trydiv(n,G[i])) is not None:
                n=v;self.d[i]-=1
            if not self.d[i]:del self.d[i]
        self.n=n
    def __bool__(a):return bool(a.n)
    def num(a,d):
        f=a.n
        for i,k in (d-a.d).items():f=rem(f*powG(i,k))
        return f
    def __add__(a,b):
        b=Q(b)
        if not a:return b
        if not b:return a
        d=a.d|b.d
        return Q(a.num(d)+b.num(d),d)
    __radd__=__add__
    def __neg__(a):
        r=Q();r.n,r.d=-a.n,a.d;return r
    def __sub__(a,b):return a+-Q(b)
    def __rsub__(a,b):return Q(b)+-a
    def __mul__(a,b):
        b=Q(b)
        return Q(a.n*b.n,a.d+b.d)
    __rmul__=__mul__
    def __truediv__(a,b):
        b=Q(b);assert b
        c,d=en(b.n)
        n=rem(a.n*sp(1/c))
        for i,k in (b.d-a.d).items():n=rem(n*powG(i,k))
        return Q(n,(a.d-b.d)+d)
    def __rtruediv__(a,b):return Q(b)/a
    def __pow__(a,n):return Q(rem(a.n**n),Counter({k:v*n for k,v in a.d.items()}))
def clear():
    G.clear();keymap.clear();powG.cache_clear()
def sat(f):
    if f:
        for g in G:
            while (v:=trydiv(f,g)) is not None:f=v
    return f
