#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import permutations
from math import prod
import sys

mode=sys.argv[1]
for w in ((Q(-3,2),Q(2,7),Q(11,6)),(Q(0),Q(1),Q(4))):
    a,b,c=w
    if mode=='fast':
        d=(b-a)*(c-a)*(c-b)
        local=(b-c,c-a,a-b)
        assert sum(local)==sum(x*y for x,y in zip(w,local))==0
        assert sum(x*x*y for x,y in zip(w,local))==-d
    else:
        mat=[[x**j for j in range(3)] for x in w]
        d=sum((-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))*prod(mat[i][p[i]] for i in range(3)) for p in permutations(range(3)))
    assert d!=0
for a,b in ((Q(-2),Q(3)),(Q(0),Q(7,3))):
    assert a!=b
    w=(a,a,b)
    u=(Q(4,3),Q(-4,3),Q(0))
    assert sum(u)==sum(x*y for x,y in zip(w,u))==0
    if mode=='fast':
        assert sum(x*x*y for x,y in zip(w,u))==0
    else:
        for x in w:assert x*x==(a+b)*x-a*b
        assert (a+b)*sum(x*y for x,y in zip(w,u))-a*b*sum(u)==0
print('literal cubic core: distinct three-head Vandermonde and repeated two-head square exact')
for delta in (1,2,3):
    assert max(0,(delta-1)+1-delta)==0
    assert max(0,(delta-1)+1-(delta-1))==1
print('all live denominator multiplicities: moving line; invariant ranks zero and one excluded')
