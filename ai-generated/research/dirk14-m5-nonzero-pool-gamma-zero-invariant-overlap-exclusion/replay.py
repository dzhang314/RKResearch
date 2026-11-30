#!/usr/bin/env python3
"""Exact local two-value and signed pooled mass realizations."""
from fractions import Fraction as F
from itertools import permutations
xs=[F(-7,3),F(-1,2),F(0),F(2,5),F(5,4)]
n=0
for a,b in permutations(xs,2):
    for mass in [F(0),F(1,56),F(2,3)]:
        u=mass*b/(b-a);v=-mass*a/(b-a)
        assert u+v==mass and u*a+v*b==0
        second=u*a*a+v*b*b
        assert second==-mass*a*b
        if not mass:assert u==v==0
        if mass and not second:
            assert a*b==0
            if not a:assert u==mass and not v
            else:assert v==mass and not u
        n+=1
assert n==60
print(f"{n} exact signed mass and quadratic-hull examples agree.")
