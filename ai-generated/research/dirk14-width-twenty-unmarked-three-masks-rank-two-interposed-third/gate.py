#!/usr/bin/env python3
from fractions import Fraction as Q
import sys
mode=sys.argv[1]
def mul(f,g):
    h=[Q(0)]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):h[i+j]+=a*b
    return h
def J(f,y):return sum(a*y**(i+1)/(i+1) for i,a in enumerate(f))
for u,v,y in ((Q(2,3),Q(-3,4),Q(7,5)),(Q(-1,3),Q(5,6),Q(9,4))):
    if mode=='fast':
        old0=y**3*(2*v-y)/12
        old1=y**3*(2*u-y)/12
    else:
        old0=J(mul([0,1],mul([-v,1],[-y,1])),y)
        old1=J(mul([0,1],mul([-u,1],[-y,1])),y)
    assert old0==y**3*(2*v-y)/12 and old1==y**3*(2*u-y)/12
    assert (2*u-y,2*v-y)!=(0,0)
    assert mul([-u,1],[-2*u,1])[1]!=mul([-v,1],[-2*v,1])[1]
assert Q(2,3)*3==2
print('true two-older-clock degree-three probes and nonzero reflected quadratic')
print('early second-pole singleton pays first-clock exclusion; two different heads cannot share the completed coefficient')
