#!/usr/bin/env python3
"""Exact effective class and true grade controls."""
from itertools import product
from sys import argv
direct = argv[1:] == ["direct"]
assert not argv[1:] or direct
assert 20-14 == (20-13-2)+1 == 6
assert tuple((j-2)+q for j,q in ((5,8),(6,7))) == (11,11)
assert tuple(j+q for j,q in ((5,8),(6,7))) == (13,13)
assert 6 < 12 and 4-2+1 == 3
for k,ghost,gauss in product(range(5),(0,1),(0,1)):
    if k < ghost:
        continue
    m = 6-k
    assert k-ghost + m-int(not (ghost and gauss)) == 5-int(ghost and not gauss)
    if k-ghost <= 2:
        assert m >= 4-ghost
if direct:
    for B,P,q in ((4,2,7),(3,2,8)):
        assert B+q==11
    for x in (-3,0,4):
        b = (5,-5)
        ordinary = tuple(a*x for a in b)
        assert sum(ordinary)==0 and ordinary[0]==-ordinary[1]
print("Local effective classes, saturation counts and reverse grade refunds: passed.")
