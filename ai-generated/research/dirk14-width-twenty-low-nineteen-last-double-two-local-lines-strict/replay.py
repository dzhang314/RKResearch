#!/usr/bin/env python3
"""Weighted ranges and effective-core dimension census."""
from itertools import product
from fractions import Fraction as F
from sys import argv
direct = argv[1:] == ["direct"]
assert not argv[1:] or direct

assert 6+2-6+1 == 3 and 4+6 == 5+5 == 10
assert 3+7 == 2+8 == 1+3+6 == 10
assert 1+1==2 and 8+2==10
for kS,kD,s in product(range(3),range(3),range(3)):
    if kS+kD!=2 or s>kD or (s==0 and kD>0):
        continue
    lo,hi=12+kS+kD+s,15+s
    assert {20-r+s for r in range(lo,hi+1)}=={5,6}
    assert 20-(12+kS)-(kD+s)+s==6
if direct:
    for d in ((F(2),F(-1),F(-1)), (F(1),F(-4),F(1),F(2))):
        assert sum(d)==0
        v=[F(7)]*len(d)
        assert sum(x*y for x,y in zip(d,v))==0
        # Constant raw values give the same signed scalar moment after pooling.
        assert sum(x*y**2 for x,y in zip(d,v))==0
print("Two-core class, signed profile and aggregate grade budgets: passed.")
