#!/usr/bin/env python3
"""Finite rank and grade spending for the cyclic exclusion."""
from fractions import Fraction
from itertools import product
from math import prod
from sys import argv
direct = argv[1:] == ["direct"]
assert not argv[1:] or direct
assert set(a+b for a,b in product(range(7),range(8))) == set(range(14))
assert 2*4+3 == 11 and 1+3+2*5 == 14
assert 4+6+1 == 11 and 1+1+5+8 == 15
assert 16-7 == 9 == 8+1
for n in range(6):
    assert 9-4-min(3,n)-max(0,4-n) >= 1
assert (6-4)==(5-3)==2
assert (7-2-5+1)==1 and (7-2-4+1)==2
if direct:
    nodes = list(range(-7,9))
    iw = [Fraction(1,prod(t-u for u in nodes if t!=u)) for t in nodes]
    vals = [sum(w*t**j for t,w in zip(nodes,iw)) for j in range(16)]
    assert vals == [0]*15+[1]
    for s in (-2,3):
        for r in (-7,5):
            assert Fraction(s**4,4)-Fraction(2*r*s**3,3)+Fraction(r*r*s*s,2) > 0
print("Signed moment and compensation dimension budgets: passed.")
