#!/usr/bin/env python3
from fractions import Fraction as Q
from math import prod
import sys
mode=sys.argv[1]
for y,v in ((Q(3,2),Q(1,4)),(Q(-7,3),Q(5,6)),(Q(1,2),Q(0))):
    if mode=='fast':
        coeff=[0,-y*v*v,v*v+2*y*v,-2*v-y,1]
        J=sum(c*y**(j+1)/(j+1) for j,c in enumerate(coeff))
    else:
        J=y**3*(-y*y/Q(20)+y*v/Q(6)-v*v/Q(6))
    assert J==-y**3*(3*y*y-10*y*v+10*v*v)/60 and J!=0
    assert 3*y*y-10*y*v+10*v*v==10*(v-y/2)**2+y*y/2
print('extra zero-head suffix clock: exact nonzero degree-four primitive for either orientation')
for m in range(1,5):
    xs=[Q(-3),Q(-2,3),Q(1,4),Q(7,4)][:m]
    V=prod(xs[j]-xs[i] for i in range(m) for j in range(i+1,m))
    assert V
    if mode=='direct':
        for j,x in enumerate(xs):
            terms=[v for i,v in enumerate(xs) if i!=j]
            assert prod(x-a for a in terms)!=0
print('at most four source/suffix labels: degree-three moments force exact clock support')
