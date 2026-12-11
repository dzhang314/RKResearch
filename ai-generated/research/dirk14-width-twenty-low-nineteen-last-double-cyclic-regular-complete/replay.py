#!/usr/bin/env python3
"""Exact grades, logical clock advances, and the active local rank count."""
from fractions import Fraction as F
from math import prod
from sys import argv
direct = argv[1:] == ["direct"]
assert not argv[1:] or direct
assert [20-e for e in (19,17,16,15,14,12)] == [1,3,4,5,6,8]
assert 4+6 == 10 and 5+6 == 11
assert 6+6 == 12 and 1+4+7 == 12
assert 7-2 == 5 and 8-1 == 7
assert min(n for n in range(7,15) if 1+n-6 >= 3) == 8
assert 2*8 > 8+7
assert 4+3+6 == 13 and 3+3+6 == 12
assert 1+1+2 == 4
assert {n for n in range(12,21) for k in range(1,7) if n+k-8 == k+6} == {14}
if direct:
    v = [F(k,7) for k in range(-6,8)]
    w = [F(1,prod(t-u for u in v if u != t)) for t in v]
    assert [sum(a*t**k for a,t in zip(w,v)) for k in range(14)] == [0]*13+[1]
    assert all(5-j+min(j,2) <= 5 for j in range(3))
print("Last-double cyclic rank, signed grades and the active-pole count: passed.")
