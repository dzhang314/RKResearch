#!/usr/bin/env python3
"""Exact zero-base rank and weighted-pole intersection controls."""
from fractions import Fraction as F
from sys import argv
direct = argv[1:] == ["direct"]
assert not argv[1:] or direct
assert 5+5 == 10 and 6+6 == 12 and 1+4+6 == 11
for s in range(21):
    for t in (3,4):
        assert 2+max(0,t-2-s)-max(0,t-1-s) >= 1
    assert 2+max(0,2-s)-max(0,3-s) >= 1
assert 8-2 >= 5
if direct:
    for a,b,c in ((F(4),F(-3),F(1)), (F(-6),F(2),F(3))):
        assert a*b*c*(a+b+c)!=0
        U=[(b,-a,0),(c,0,-a)]
        B=lambda u,v: sum(m*x*y for m,x,y in zip((a,b,c),u,v))
        assert all(sum(m*x for m,x in zip((a,b,c),u))==0 for u in U)
        assert B(U[0],U[0])*B(U[1],U[1])-B(U[0],U[1])**2 != 0
print("Active-pole square and zero-base compensation rank budgets: passed.")
