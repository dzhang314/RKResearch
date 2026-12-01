#!/usr/bin/env python3
"""True reflected grid symmetry and every ordered proper cubic third-law placement."""
from itertools import combinations
from math import comb,isqrt,prod

D=(1,-27,225,-825,1485,-1287,429)
assert tuple((-1)**i*sum(D[j]*comb(j,i) for j in range(i,7))
             for i in range(7))==D
def ev(P,x,p):
    r=0
    for k in reversed(P): r=(r*x+k)%p
    return r
def law(x,y,z): return z*(x*x+y*y-4*x*y)+x*y*(x+y)
for p in (1237,1361,202751,202987):
    assert 429%p and all(p%d for d in range(2,isqrt(p)+1))
    R=tuple(r for r in range(p) if ev(D,r,p)==0)
    assert len(R)==6 and 0 not in R and 1 not in R
    assert sorted((1-r)%p for r in R)==list(R)
    T=[law(x,y,z)%p for z in R for x,y in combinations([r for r in R if r!=z],2)]
    assert len(T)==60 and all(T)
    print(f"{p}: all 60 distinct proper reflected placements commute with exchanging the first two; nonzero product {prod(T)%p}")
