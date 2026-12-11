#!/usr/bin/env python3
"""One-local completion: trace caps and multiplication budgets."""
from fractions import Fraction as F
from sys import argv
direct = argv[1:] == ["direct"]
assert not argv[1:] or direct
assert 8+1 == 10-1
assert 5+5 == 10 and 1+3+7 == 11
assert 20-(14+2)+1 == 20-15 == 5
assert 8+9+1==18 and 20-18==2 and 20-17==3
assert 7-1-1 == 5
if direct:
    for l0 in (F(-13,2),F(5,8)):
        vals = [F(i,2) for i in range(-9,20)]
        assert l0 not in vals
        assert all((t-l0)*(t**5+1/(t-l0))==(t-l0)*t**5+1 for t in vals)
    for d,r in ((F(-1,3),F(2,7)),(F(5,4),F(-4,3))):
        assert d**4/4-2*r*d**3/3+r*r*d*d/2>0
print("One-local-line pole, trace and refunded fifth budgets: passed.")
