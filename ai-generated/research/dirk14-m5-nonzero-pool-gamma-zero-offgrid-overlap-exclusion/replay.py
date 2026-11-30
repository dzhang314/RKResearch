#!/usr/bin/env python3
"""Small lifted exact checks of the local identities, not simulated tableaux."""
from fractions import Fraction as F
from itertools import product

v=[F(-4,3),F(-3,2),F(-1,6),F(0),F(3,5),F(8,3)]
count=0
for z1,z2,q,d,r in product(v,repeat=5):
    if z1==z2 or not q or not d or not r:continue
    # q applied to the two coordinate values reads q on 1 and 0 on Z.
    b1=q*z2/(z2-z1);b2=-q*z1/(z2-z1)
    assert b1+b2==q and b1*z1+b2*z2==0
    for z in (z1,z2):
        assert z*z==(z1+z2)*z-z1*z2
    test=b1*z1*(r+d*z1)+b2*z2*(r+d*z2)
    assert test==-d*q*z1*z2
    if test==0:
        assert z1==0 or z2==0
    for P in v:
        if r*r-P*r==0:assert r==P
    count+=1
assert count==3750
print(f"{count} exact signed rational two-amplitude and constant-square tests passed.")
