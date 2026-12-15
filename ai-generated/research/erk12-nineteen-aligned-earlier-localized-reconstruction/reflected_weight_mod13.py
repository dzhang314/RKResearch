#!/usr/bin/env python3
"""Section 19: reflected weight X dX. No dependencies beyond Python."""
from math import prod

p = 13
coeff = (40, -118, 126, -57, 9)  # X^(4-i) x^i in F(X;x)
expected = (
    (1, 4, 1, 5, 9, 3, 10, 10, 7, 3, 0, 3, 1),
    (11, 7, 2, 12, 8, 9, 0, 12, 10, 4, 4, 6, 1),
)

def det(x, last):
    # Integral of X^(j+k+1) F(X;x) on [0,1].
    m = [[sum(c * x**i * pow(j+k+6-i, -1, p) for i, c in enumerate(coeff)) % p
          for k in range(3)] for j in (0, 1, last)]
    return sum(s * prod(m[i][(a+s*i) % 3] for i in range(3))
               for a in range(3) for s in (1, -1)) % p

# Each minor has degree <= 12. Thirteen field values prove coefficient equality.
for last, f in zip((2, 3), expected):
    assert len(f) == 13 and f[0] % p
    for x in range(p):
        assert det(x, last) == sum(c*x**i for i,c in enumerate(reversed(f))) % p

# Descending coefficients, Euclidean algorithm over F_13 (not just a root test).
a, b = map(list, expected)
while b:
    while len(a) >= len(b):
        scale = a[0] * pow(b[0], -1, p)
        for i,c in enumerate(b):
            a[i] = (a[i] - scale*c) % p
        while a and not a[0]:
            a.pop(0)
    a, b = b, a
assert len(a) == 1 and a[0]
print("X dX mod 13: both degree 12; gcd degree 0")
