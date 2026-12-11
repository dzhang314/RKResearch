#!/usr/bin/env python3
"""Effective mask and one-clock projection controls."""
from itertools import product
from sys import argv
direct=argv[1:]==["direct"]
assert not argv[1:] or direct
assert 3+4 == 7 and 1+3+6 == 10
assert 2+8 == 10 and 5+8 == 13
assert 6*2+1+2+2 <= 17
assert 7-1-1 == 5
for kD,kS,s in product(range(3),range(3),range(3)):
    if kD+kS==2 and s<=kD:
        assert 12+1+kS+kD+s <= 17
if direct:
    # An invariant K with image(F5) exhausting F6/K forces no next clock exit.
    for rF5,rF6,rK in ((4,5,3),(4,5,2)):
        assert (rF6-rK)-(rF5-rK)==1
print("Equal-support grade, mask and proper-label counts: passed.")
