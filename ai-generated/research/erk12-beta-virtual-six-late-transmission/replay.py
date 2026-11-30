"""Recalculate the actual shifted-family identities directly on raw taps."""
from pathlib import Path
import json,hashlib
from math import prod
from fractions import Fraction as Q
from functools import lru_cache
import sympy as s
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
def graft(t):
    yield tuple(sorted(t+((),)))
    for i,a in enumerate(t):
        for b in graft(a):yield tuple(sorted(t[:i]+(b,)+t[i+1:]))
def trees(n):
    A=[()]
    for i in range(n):
        yield from A
        if i+1<n:A=sorted({y for x in A for y in graft(x)})
def ve(t):return tuple(map(ve,t))
def dot(u,v):return sum(a*b for a,b in zip(u,v,strict=True))
def run():
    data=Path(__file__).with_name('literal.json').read_bytes()
    d=json.loads(data);A=[list(map(Q,r))for r in d['A']]
    z,L,B,k=(list(map(Q,d[n]))for n in ('d','L','B','family_depth'))
    assert len(A)==14 and all(len(r)==i for i,r in enumerate(A))
    c=list(map(sum,A))
    assert [c[i]for i in (8,9,10,11,12,13)]==[1,Q(1,2),Q(1,4),Q(7,10),Q(4,5),1]
    assert A[8]==L and A[-1]==[u+v for u,v in zip([2*a-b for a,b in zip(L,B,strict=True)]+[Q(0)]*5,z,strict=True)]
    assert z[-1]==1
    J={};Err=[];slope=[]
    t0,a0=d['witness'];t0=ve(t0);a0=Q(a0)
    for t in trees(7):
        n=size(t)
        f=[prod(J[u][i]for u in t)for i in range(14)]
        p=[dot(r,f[:i])for i,r in enumerate(A)]
        J[t]=[n*y for y in p]
        if n<=6:
            assert not dot(z,f[:-1])
            assert dot(B,f[:8])==2*p[8]-p[-1]==Q(1,n)
            assert p[12]==c[12]**n/n
            if n<=5:assert all(p[i]==c[i]**n/n for i in (8,9,10,11,12,13))
            D=[p[i]-c[i]**n/n for i in (9,10,11)]
            T=dot(B,f[:8])-p[8]
            assert T==dot(D,k)
            Err.append(D)
        if t==t0:assert dot(z,f[:-1])==a0 and a0
    assert len(Err)==37 and s.Matrix(Err).rank()==3
    print('Independent literal replay: 37 actual preserved input shapes, three genuine primitive coordinates, grade-eight transmitting witness.')
    print('Literal SHA-256:',hashlib.sha256(data).hexdigest())
if __name__=='__main__':run()
