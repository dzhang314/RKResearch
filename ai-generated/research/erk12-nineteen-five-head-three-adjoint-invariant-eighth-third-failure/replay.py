#!/usr/bin/env python3
"""Exact coefficient checks for the repeated fixed clock and raw donor tests."""
from fractions import Fraction as Q


def add(a, b):
    out = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        out[i] += x
    for i, x in enumerate(b):
        out[i] += x
    return out


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def scale(a, k):
    return [x * k for x in a]


D = [-1, 20, -120, 300, -330, 132]
D2 = [x * 2**i for i, x in enumerate(D)]
U = [37376, -1512000, 15469440, -50899200, 51870720]
V = [-38293, 727800, -2701920, 3616800, -1620960]
assert add(mul(U, D), mul(V, D2)) == [917] + [0] * 9

# Normalize chi to one; this does not change any guarded ratios in the proof.
raw = add([0, 1], scale([0, -Q(2, 3), 1], -3))
assert raw == [0, 3, -3]
repeat = add(scale(mul([-Q(1, 2), 1], [Q(3, 2), -1]), 4),
             scale(mul([-1, 1], [-1, 1]), 3))
assert repeat == [0, 2, -1]
assert mul([0, 1], mul([-1, 1], [-Q(1, 2), 1])) == [0, Q(1, 2), -Q(3, 2), 1]
print('EXACT: D(X), D(2X) integer Bezout 917; reflected repeat polynomial X(2-X); raw donor polynomial 3X(1-X)')
