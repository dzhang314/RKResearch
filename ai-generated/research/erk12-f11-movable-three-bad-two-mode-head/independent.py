"""Separate leaf-graft replay of literal scalar-site and primitive truth."""
from functools import lru_cache
from math import prod
from head import build
from head import J,S,X

F,x,y,sig,H,ACT,A,D,qx,qy=build()
Z,O=F.zero,F.one
def add_leaf(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in add_leaf(u):
            yield tuple(sorted(t[:i]+(v,)+t[i+1:]))

def dot(u,v):
    return sum(a*b for a,b in zip(u,v))

def imarg(t):
    return prod(imarg(u)*size(u)for u in t)

@lru_cache(None)
def size(t):
    return 1+sum(size(u)for u in t)

@lru_cache(None)
def literal(t):
    P=[literal(u)for u in t]
    return [prod((dot(r,u) for u in P),start=O)for r in A]

levels=[{()}]
for n in range(1,7):
    levels.append({u for t in levels[-1]for u in add_leaf(t)})
assert [len(l)for l in levels]==[1,1,2,4,9,20,48]
q=F.to_sympy(x)
assert S.ask(S.Q.positive(q-S.Rational(121,100))) is True
assert S.ask(S.Q.positive(S.Rational(122,100)-q)) is True
fail=[]
for n,tt in enumerate(levels,1):
    for t in tt:
        a=literal(t)
        g=O/imarg(t)
        assert a[10]==g*y**(n-1)
        if n<=6:
            model=[g if j==n-1 else Z for j in range(6)]
            assert [dot(row,a)for row in D]==model
            assert a[9]==g*x**(n-1)
            for _,i,z in ACT:
                d=J(model,z)-dot(A[i],a)
                assert bool(d)==(n==6)
            assert dot(A[10],a)==J(model,y)
        if n==7 and len(t)==1:
            fail.append(a[9]-g*x**6)
assert len(fail)==20 and all(fail)
print("independent leaf-graft: 37 exact dense models and x/y stage reads; 85 true y profiles")
print("all 20 size-seven unary x-stage values fail, and all three bad sites fail the actual size-six primitive on every original size-six child")
