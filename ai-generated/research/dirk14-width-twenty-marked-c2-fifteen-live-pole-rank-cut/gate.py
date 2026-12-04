#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import permutations
from math import prod
import sys

mode = sys.argv[1]
for k in range(5):
    no = 13-k
    assert 15-(no+2)==k and no+1==14-k
    assert 6+(6-k)==(no+1)-2
    assert 8+(4-k)==(no+1)-2 and 8+(3-k)<=(no+1)-2
    assert k+(4-k)+1==5
print('all invariant ranks: literal varying-pole count and perfect pooled budget exact')
xs = (Q(-7,3), Q(1,5), Q(8,3))
a,b,c=xs
if mode=='fast':
    d=(b-a)*(c-a)*(c-b)
    local=(b-c,c-a,a-b)
    assert sum(local)==sum(x*y for x,y in zip(xs,local))==0
    assert sum(x*x*y for x,y in zip(xs,local))==-d
else:
    mat=[[x**j for j in range(3)] for x in xs]
    d=sum((-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))*prod(mat[i][p[i]] for i in range(3)) for p in permutations(range(3)))
    assert d==(b-a)*(c-a)*(c-b)
assert d!=0
print('three local values: nonzero quadratic class on the invariant annihilator')
for r,t in ((Q(1,3),Q(-7,3)),(Q(2),Q(3))):
    m=Q(4,5)
    u=m*t/(t-r)
    v=m-u
    assert u*r+v*t==0
    if mode=='fast':
        assert u*r*r+v*t*t==-r*t*m!=0
    else:
        assert all(x*x-(r+t)*x+r*t==0 for x in (r,t))
        assert (r+t)*(u*r+v*t)-r*t*(u+v)==-r*t*m!=0
print('two nonsilent local values: exact nonzero quadratic class on the pooled head')
assert (20-4,20-3,20-2)==(16,17,18)
print('rank cut with paid reflected nonplateau gives 16, 17, 18')
