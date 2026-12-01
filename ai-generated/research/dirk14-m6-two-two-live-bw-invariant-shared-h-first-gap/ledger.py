#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
sweeps=0
for s,t,a,b in product(map(Q,(-2,-1,1,3)),repeat=4):
    if s==t:
        continue
    z1=s*a+t*b
    z2=s*s*a+t*t*b
    if direct:
        det=s*(t*t)-t*(s*s)
        b0=(s*z2-s*s*z1)/det
        a0=(t*t*z1-t*z2)/det
    else:
        a0=(z2-t*z1)/(s*(s-t))
        b0=(z2-s*z1)/(t*(t-s))
    assert (a0,b0)==(a,b)
    assert a0*s**4+b0*t**4==a*s**4+b*t**4
    sweeps+=1
for eps in (0,1):
    for formal in (0,1):
        nG=1+eps
        nL=2+formal+1-nG
        assert nL+nG-1==2+formal
        if eps and nL==1:
            a=Q(2)
            ghost=(a,-a)
            live=-sum(ghost)
            assert not live
            for w in (Q(1),Q(-2)):
                assert ghost[0]*w+ghost[1]*(-w)
print("Physical mask moment determinacy and local hyperplane occupancy",sweeps,4)
