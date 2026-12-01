"""Exact independent replay of the ordinary shifted Legendre six reads."""
from fractions import Fraction
from math import comb

p = (1, -42, 420, -1680, 3150, -2772, 924)
assert p == tuple((-1)**k * comb(6, k) * comb(6+k, k) for k in range(7))
assert p[0] == sum(p) == 1
assert all(27720 % d == 0 for d in range(1, 13))
v = tuple(sum(Fraction(a, i+j+1) for j, a in enumerate(p)) for i in range(6))
assert v == (0,)*6
print("Exact L6 moments:", *v)
