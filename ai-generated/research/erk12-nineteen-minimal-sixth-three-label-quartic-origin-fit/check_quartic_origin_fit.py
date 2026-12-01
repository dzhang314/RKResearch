#!/usr/bin/env python3
"""Exact original grade-five origin Legendre moment receipt."""

from fractions import Fraction
from math import lcm

legendre = [1, -42, 420, -1680, 3150, -2772, 924]
assert legendre[0] == 1
assert len(legendre) == 7 and legendre[-1] != 0
denom = lcm(*range(1, 13))
assert denom == 27720
for j in range(6):
    reduced = sum(Fraction(a, i + j + 1) for (i, a) in enumerate(legendre))
    scaled = sum(a * (denom // (i + j + 1)) for (i, a) in enumerate(legendre))
    assert reduced == scaled == 0
print("literal origin Legendre-six annihilator and degree guard PASS")
