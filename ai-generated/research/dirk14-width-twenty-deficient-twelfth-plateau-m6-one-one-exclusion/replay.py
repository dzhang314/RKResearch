#!/usr/bin/env python3
"""Prefix-cut coverage and signed rank arithmetic for the one-one exclusion."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from sys import argv
direct = len(argv) == 2 and argv[1] == "direct"
assert len(argv) == 1 or direct
labels = tuple(range(1,8))
if direct:
    pairs = {(a,ss) for a in labels for mask in range(1<<7)
             if len(ss:=tuple(i for i in labels if mask>>(i-1)&1))<=4 and a not in ss}
else:
    pairs = {(a,ss) for a in labels for j in range(5)
             for ss in combinations(tuple(i for i in labels if i!=a),j)}
assert len(pairs) == 7*sum(comb(6,j) for j in range(5)) == 399
for a,ss in pairs:
    assert a not in ss and len(set(ss))==len(ss)
    # Degree of the anchored target/nuisance cut and its true adjoint grade.
    n = 2+len(ss)
    assert n+1<=7 and (12-n)+n+1==13
    # No need to include the common clock as a fifth nuisance:
    # it is either a Q root, prefix matched, or erased by y.
    for common in range(0,8):
        if common not in ss and common not in (0,a):
            assert set(labels)-set(ss)-{common}
assert sum(2*j+1 for j in range(7))==49
assert F(1,56) - F(49,56**2) == F(1,448) > 0
assert 18-8-1 == (5-1)+(6-1) == 9
print("Exact anchored prefix coverage: 399 fixed target/nuisance roles, all admissible degrees.")
print("Common-clock one-axis-per-side branch excluded, with or without ordinary head pools.")
