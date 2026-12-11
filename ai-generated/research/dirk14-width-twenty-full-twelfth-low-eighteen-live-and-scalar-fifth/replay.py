#!/usr/bin/env python3
"""Exact dimension, signed grade and clean-cap controls."""
from itertools import product
from sys import argv
direct = argv[1:] == ["direct"]
assert not argv[1:] or direct
for q in (5, 6):
    assert (q + 3) + 7 == q + 10
    assert (q + 10) - 1 == q + 9
for local in (0, 1):
    assert (5 + 3) + 6 + local == 14 + local
    assert (14 + local) - (1 + local) == 13
assert 5 + 2 > 6
assert 5 + 8 == 6 + 7 == 13
assert 4 + 8 == 5 + 7 == 12
assert 3 + 2 * 2 + 4 == 11
assert 2 * (2 + 4) == 12
assert 3 + 3 + 6 == 12
assert 4 + 3 + 6 == 13
for off, rank in ((5, 3), (4, 2)):
    for m, ghost, gauss in product(range(off + 1), (0, 1), (0, 1)):
        k = off - m
        if k < ghost:
            continue
        cap = 0 if m < 2 else m - (1 if gauss and ghost else 2)
        if cap == 0:
            continue
        assert k - ghost + cap == rank - int(ghost and not gauss)
if direct:
    from fractions import Fraction as F
    a, t, da, dt = F(-3, 7), F(5, 4), F(2, 9), F(-1, 3)
    assert da * (t * dt) - dt * (a * da) == (t - a) * da * dt != 0
    for ratio in (F(0), F(1), F(30, 7), F(-23, 19)):
        slopes = (ratio, (30 - 7 * ratio) / 8)
        assert any(slopes)
        assert slopes[0] * 7 + slopes[1] * 8 == 30
print("Repeated-clock rank, physical counts, and clean profile budgets: passed.")
