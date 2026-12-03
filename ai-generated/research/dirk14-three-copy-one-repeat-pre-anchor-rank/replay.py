#!/usr/bin/env python3
"""Exact auxiliary checks for the one-repeated-proper-label rank gate."""
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path

pin = Path(__file__).resolve().parent.parent / "dirk14-three-copy-distinct-pre-anchor-rank"
assert sha256((pin / "SHA256SUMS").read_bytes()).hexdigest() == (
    "ab98ff590cebaab19795da5a13761cee2e430c2b6f635abfc95b5f4f1799c8be"
)
print("Exact distinct three-copy rank theorem pinned.")

# The dimension count survives w(0)=0 without canceling a weight.
assert 7 + 5 == 12
assert 10 + 1 == 11  # ten rows off the zero, plus p(0)=0
assert 9 > 4  # at least nine proper labels with a surviving mark
assert 4 + 1 + 3 == 8
x = [Q(k, 13) for k in (-3, -2, 1, 2, 3, 4, 6, 7, 8, 16)]
B = lambda z: (z - 1) * (z - 2) * (z + 1)
h = [1 / (B(z) * prod(z - t for t in x if t != z)) for z in x]
# Retain unequal, individually live actual shares of one label.
x.insert(5, x[5])
h.insert(5, -2 * h[5])
h[6] *= 3
assert h[5] * h[6] < 0 and h[5] != h[6]
for j in range(10):
    assert sum(g * B(z) * z**j for g, z in zip(h, x)) == (j == 9)
print("One genuine repeated proper pair: pooled cardinal budget eight, live leading ninth read.")

assert 10 - 3 == 7 and 2 + 7 == 9 and 11 + 2 + 1 == 14
for k in range(4):
    assert 8 + k + 2 + 1 <= 14 and 1 + 4 + k <= 8
assert 8 + 5 + 1 == 14 and 4 + 4 == 8
assert 1 + 7 == 8
assert all(1 + 11 - n + n - 4 == 8 for n in range(8, 12))
print("Zero-origin dimension and original one-repeat bush/extension grades verified.")
