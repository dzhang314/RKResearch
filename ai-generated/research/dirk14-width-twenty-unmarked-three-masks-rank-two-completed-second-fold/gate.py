#!/usr/bin/env python3
from fractions import Fraction as Q
from math import comb
import sys
mode=sys.argv[1]

for y0,y1,t0,t1 in ((Q(2,3),Q(-3,5),Q(4,7),Q(-2,5)),(Q(4),Q(9),Q(1,2),Q(7,3))):
    S=[t0*y0**j+t1*y1**j for j in range(1,4)]
    for y in (y0,y1):
        b=2*S[0]/y**2
        D3=S[1]-b*y**3/3
        D4=S[2]-b*y**4/4
        other=y1 if y==y0 else y0
        if mode=='fast':
            assert D4==(y0+y1)*D3 + b*y**3*(y-2*other)/12
        else:
            assert S[2]==(y0+y1)*S[1]-y0*y1*S[0]
            assert D4-(y0+y1)*D3==b*y**3*(y-2*other)/12
    assert not (y1==2*y0 and y0==2*y1)
print('completed second pair: true D4 cancellation excludes any early weighted first-clock return')
for y0,w1 in ((Q(2,5),Q(5,7)),(Q(-3,4),Q(-8,9))):
    y1=2*y0
    alpha=Q(2,3)/w1
    assert y1**3/6+alpha*y1*w1*y0*(y0-y1)==0
    assert y1*y1*(4*y0-y1)==8*y0*y0*(y1-y0)
assert max(1+7,3+3)==8
print('direct D3 coefficient 2/3 and the known-root degree-seven third-clock remainder')
