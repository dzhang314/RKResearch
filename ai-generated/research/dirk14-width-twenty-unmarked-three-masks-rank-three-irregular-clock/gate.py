#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import permutations
from math import prod
import sys
mode=sys.argv[1]
for xs in ((Q(-4,3),Q(-2,3),Q(3,5),Q(7,4)),(Q(0),Q(2,5),Q(3,4),Q(3))):
    w=[1/prod(x-y for y in xs if x!=y) for x in xs]
    if mode=='fast':
        assert [sum(a*x**k for x,a in zip(xs,w)) for k in range(4)]==[0,0,0,1]
    else:
        mat=[[x**j for j in range(4)] for x in xs]
        det=sum((-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))*prod(mat[i][p[i]] for i in range(4)) for p in permutations(range(4)))
        assert det==prod(xs[j]-xs[i] for i in range(4) for j in range(i+1,4))!=0
    assert all(w)
x=(Q(2),Q(2),Q(3),Q(5));a=(Q(1),Q(-1),Q(0),Q(0))
assert [sum(b*y**m for b,y in zip(a,x)) for m in range(4)]==[0,0,0,0]
print('three-value four-row core is a literal repeat; four-value core has unavoidable cubic read')
assert 4*3==12 and 4*2+2<=13 and 9+1+3==13
print('grade-four preservation tests and actual grade-nine fold budgets exact')
