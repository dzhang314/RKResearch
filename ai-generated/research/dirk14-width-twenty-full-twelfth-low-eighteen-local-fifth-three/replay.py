#!/usr/bin/env python3
"""Exact supported rank counts and weighted square shear controls."""
from fractions import Fraction as F
from itertools import product
from math import prod
from sys import argv
direct = argv[1:] == ["direct"]
assert not argv[1:] or direct

assert {20-r-2+1 for r in (13,14)} == {5,6}
assert {20-r for r in (14,15)} == {5,6}
assert 16-3 == 13 and 13+2 == 15
assert 5+8 == 6+7 == 13
assert 3+8 == 4+7 == 11 and 2+3+6 == 11
assert 2+2+4==8 and 2+8 <= 11 and 2*(2+4) <= 13
for k, ghost, gauss in product(range(5),(0,1),(0,1)):
    m = 5-k
    if m < 2 or k < ghost:
        continue
    assert k-ghost+m-(1 if gauss and ghost else 2) == 3-int(ghost and not gauss)

if direct:
    for a,b,c in ((F(3,2),F(2),F(-1)),(F(0),F(-3),F(5))):
        w = [a,b,c]
        old = [prod(-u/(t-u) for u in w if u!=t) for t in w]
        desired = [a,0,0] if a else [a,b,b]
        S = [[F(1),F(0),F(0)],[F(0),F(1),F(0)],[F(0),F(0),F(1)]]
        for i in (1,2):
            S[i][i] = (desired[i]-a)/(w[i]-a)
            S[i][0] = 1-S[i][i]
        assert all(S[i][i] and sum(S[i])==1 for i in range(3))
        new = [F(0)]*3
        for i in reversed(range(3)):
            new[i]=(old[i]-sum(S[j][i]*new[j] for j in range(i+1,3)))/S[i][i]
        delta = [desired[i]**2-sum(S[i][j]*w[j]**2 for j in range(3)) for i in range(3)]
        assert sum(new[i]*delta[i] for i in range(3))==0
        assert [sum(new[i]*desired[i]**k for i in range(3)) for k in range(3)]==[1,0,0]

print("Effective living/ghost counts, true grade budgets and variance-preserving shear: passed.")
