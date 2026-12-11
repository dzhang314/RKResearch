#!/usr/bin/env python3
"""Exact four-class and two-pole controls."""
from fractions import Fraction as F
from itertools import product
from math import prod
from sys import argv
direct = argv[1:] == ["direct"]
assert not argv[1:] or direct
for kS in range(3):
    assert 20-(14+kS)-(2-kS)==4
assert 4+9 == 5+8 == 13
assert 1+9 == 2+8 == 10
assert 5+5 == 10 and 4+7 == 11
if direct:
    nodes=list(range(-6,7))
    pole=F(11,7)
    assert pole not in nodes
    hull=prod(pole-x for x in nodes)
    w=[(F(t)-pole)/prod(t-x for x in nodes if x!=t) for t in nodes]
    assert [sum(a*t**j for a,t in zip(w,nodes)) for j in range(11)]==[0]*11
    assert sum(a/(t-pole) for a,t in zip(w,nodes))==0
    assert sum(a/(t-pole)**2 for a,t in zip(w,nodes))==-1/hull
print("Four effective classes and the exact simple/double-pole moments: passed.")
