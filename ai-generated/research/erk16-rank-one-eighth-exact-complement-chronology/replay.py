#!/usr/bin/env python3
"""Exact small checks for generic rank-one offseed chronology."""
from fractions import Fraction as F
from itertools import combinations

# Monic cubic orthogonal for the weight X.
p3 = [F(-4, 35), F(6, 7), F(-12, 7), F(1)]
assert all(sum(c / (i + j + 2) for i, c in enumerate(p3)) == 0
           for j in range(3))

def mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out

actual = [[F(0)] * (j + 2) + [c / (i + j + 2)
          for i, c in enumerate(mul(p3, [-1, 1]))] for j in (0, 1)]
rhs = [[F(0)] * (j + 2) + [v / 210 for v in
        mul([1, -2, 1], reduced)] for j, reduced in
       enumerate([[12, -44, 35], [8, -35, 30]])]
assert actual == rhs
assert all(30 * v * v - 35 * v + 8 for v in (F(2, 5), F(6, 7)))
print("normalized cubic second-stage pair: exactly the roots 0 and 1 in common")

# Fixed monic degree-six orthogonal polynomial (times 429) for X(1-X).
coeffs = [1, -27, 225, -825, 1485, -1287, 429]
assert all(sum(F(c, i + j + 2) - F(c, i + j + 3)
               for i, c in enumerate(coeffs)) == 0 for j in range(6))
p = 131
assert all(p % d for d in range(2, 12))
roots = [a for a in range(p) if sum(c * pow(a, i, p)
         for i, c in enumerate(coeffs)) % p == 0]
assert roots == [4, 12, 27, 105, 120, 128]
assert 0 not in roots and 1 not in roots
count = 0
for a in roots:
    for v, w in combinations([r for r in roots if r != a], 2):
        integral = sum(c * pow(a, i + 2, p) * pow(i + 2, -1, p)
                       for i, c in enumerate([v*w, -v-w, 1])) % p
        assert integral != 0, (a, v, w)
        count += 1
assert count == 60
print(f"fixed degree-seven hull: {count} nonzero first-stage primitives at p={p}")