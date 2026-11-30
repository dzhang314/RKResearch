"""Independent literal leaf-graft and original strict-row replay."""
import sympy as s
from fractions import Fraction as F
from math import prod
from functools import lru_cache
from pathlib import Path
import json,hashlib

@lru_cache(None)
def n(t):return 1+sum(map(n,t))
def grow(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in grow(u):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def alltrees(m):
    h=[()]
    for i in range(m):
        yield from h
        if i+1<m:h=sorted({t for v in h for t in grow(v)})
def dot(a,b):return sum(u*v for u,v in zip(a,b,strict=True))
def main():
    raw=Path(__file__).with_name('literal.json').read_bytes()
    d=json.loads(raw);A=[list(map(F,a))for a in d['A']]
    B,L,D=[list(map(F,d[k]))for k in ('B','L','old_clone_delta')]
    assert len(A)==14 and all(len(a)==j for j,a in enumerate(A))
    c=list(map(sum,A));assert c[10:]==list(map(F,['1/2','1/4','7/10','4/5']))
    assert c[8]==c[9]==1;assert A[8]==L and A[9]==[2*a-b for a,b in zip(L,B,strict=True)]+[F(0)]
    assert A[7]==[u+v for u,v in zip(A[5]+[F(0)]*2,D,strict=True)]
    P={};D0={};T=list(alltrees(7))
    for t in T:
        d0=[prod(P[a][j]for a in t)for j in range(14)]
        D0[t]=d0;P[t]=[n(t)*dot(a,d0[:j])for j,a in enumerate(A)]
        if n(t)<=5:
            assert d0[5]==d0[7]
            assert dot(B,d0[:8])==dot(L,d0[:8])==F(1,n(t))
            assert all(P[t][i]==c[i]**n(t)for i in (8,9,10,11,12,13))
        if n(t)==6:
            assert dot(B,d0[:8])==F(1,6)
            assert P[t][13]==c[13]**6
        if n(t)<=6:assert d0[8:10]==[F(1),F(1)]
    assert sum(n(t)<=6 for t in T)==37 and sum(n(t)<=5 for t in T)==17
    assert any(D0[t][5]!=D0[t][7]for t in T if n(t)==6)
    assert any(D0[t][8]!=D0[t][9]for t in T if n(t)==7)
    assert sum(dot(L,D0[t][:8])!=F(1,6)for t in T if n(t)==6)>0
    assert len([t for t in T if n(t)==6 and P[t][10]!=c[10]**6])>0
    rs=[]
    for k in (11,12,13):
        Ff=[D0[t][:k] for t in T if n(t)<=6];N=[[int(n(t)==j+1)for j in range(6)]for t in T if n(t)<=6]
        rs.append((s.Matrix(Ff).rank(),s.Matrix([a+b for a,b in zip(Ff,N,strict=True)]).rank()))
    assert rs==[(10,12),(11,12),(12,12)]
    assert all(A[-1][i]for i in [10,11,12])
    print('Independent 85-shape strict replay; 37 B6 tests, 17 L5 tests, actual first grade-seven family differences and all three donor ranks.')
    print('Literal SHA-256:',hashlib.sha256(raw).hexdigest())

if __name__=='__main__':main()
