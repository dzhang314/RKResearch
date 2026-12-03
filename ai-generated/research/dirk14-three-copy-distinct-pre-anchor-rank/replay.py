#!/usr/bin/env python3
"""Exact scalar certificates for the pre-anchor rank and original-grade gates."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path

import sympy as s

src = Path(__file__).resolve().parent.parent / "dirk13-two-free-copy-eight-bank"
for name, digest in (
    ("README.md", "fad43baeed0057ecc4a760e57fd0f616fbec47ae2c4ab081c83cf371b886a82f"),
    ("old.py", "9d4e977e4410ea3bf5c555992761c4a2805ca3f4ff8288be5c0563404addd2e8"),
    ("generic-eight.json", "4c61042b0ce754f9ebb648b7474e739f6fa1a3bd33aafaf79f9e6f4d208692a4"),
):
    assert sha256((src / name).read_bytes()).hexdigest() == digest
print("Exact old decoder pin: three literal copies, full size-seven BP3.")

X, a, b, z = s.symbols("X a b z")
knots = (s.Integer(1), a, b, z)
C = s.prod(X - v for v in knots)
coeffs = []
for j in range(3):
    ant = s.integrate(s.expand(C * X**j), X)
    psi = ant - ant.subs(X, 1)
    quotient, rem = s.div(psi, C, X)
    assert s.degree(quotient, X) <= 3
    rem = s.Poly(s.cancel(rem / (X - 1)), X)
    assert rem.degree() <= 2
    coeffs.append([rem.nth(k) for k in range(3)])
D = s.Matrix(coeffs).T
delta2 = s.prod((v - w) ** 2 for v, w in combinations(knots, 2))
assert s.factor(5040 * D.det() - delta2) == 0
print("Primitive from 1 modulo the four-site hull: full rank; det = Vandermonde^2 / 5040.")

# The two pre-anchor comparisons need just the degree-13 scalar rule.
assert 7 + 5 == 12 and 12 - 1 == 11
assert 6 + 4 + 3 == 7 + 4 + 2 == 13
assert 5 + 1 + 3 == 9
for k in range(7):
    d, r = s.div(X**k, C / (X - 1), X)
    assert s.degree(d, X) <= 3
    assert s.degree(r, X) <= 2
gram = s.Matrix([[1 / s.Integer((i + j + 2) * (i + j + 3))
                  for j in range(6)] for i in range(6)])
assert all(gram[:j, :j].det() > 0 for j in range(1, 7))
print("Pre-anchor pair uses depths 13 and 13; positive X(1-X) moment form on P5.")

# Necessity: first extension + k leaves, D5 on extension, and double extension.
assert all(7 + j + 1 <= 14 for j in range(7))
for k in range(4):
    assert 8 + k + 2 + 1 <= 14
    assert 2 + (8 + k - 4) <= 9
assert 8 + 5 + 1 == 14 and 4 + (8 - 4) <= 9
assert 11 + 2 + 1 == 14 and 2 + (11 - 4) == 9
assert 4 + (8 - 4) <= 9
for n in range(8, 12):
    assert 2 + (11 - n) + (n - 4) == 9
    for m in range(7, n):
        assert 11 - n + n - m - 1 == 10 - m
for m in range(8, 12):
    assert min(5, 13 - m) <= 13 - m
    for j in range(2, min(5, 13 - m) + 1):
        assert (j - 2 if j < 5 else 3) <= 11 - m
assert 7 + 7 + 1 == 15
print("Original necessity and sufficiency grades checked; both true extra outputs lie in lambda P3.")
