#!/usr/bin/env python3
"""Independently reconstruct the anchored kernel and check both exact eliminants."""

import sympy as s

X, x, a = s.symbols("X x a")
hilbert = s.Matrix(6, 6, lambda i, j: s.Rational(1, i + j + 2))
inv = hilbert.inv()
vectors = s.Matrix([[X**i for i in range(6)]])
model = s.expand(X * (vectors * inv * s.Matrix([(1 - x)**i for i in range(6)]))[0])
assert model.subs(X, 0) == 0
for j in range(6):
    assert s.expand(s.integrate(X**j * model, (X, 0, 1)) - (1 - x)**j) == 0
remainder = s.Poly(s.rem(model.subs(X, 1 - a*x).expand(), 10*a*a - 8*a + 1, a), a)
P = s.Poly(remainder.nth(0) * s.Rational(3125, 21), x, domain=s.ZZ)
Q = s.Poly(remainder.nth(1) * s.Rational(3125, 63), x, domain=s.ZZ)
p = [6250, -125000, 662500, 960000, -23770125, 109264140, -264053577,
     386806245, -355395810, 200595780, -63624330, 8674974]
q = [0, -43750, 1400000, -15347500, 86982000, -293081565, 625251192,
     -866173770, 776381760, -433755630, 137047680, -18661104]
assert [P.nth(i) for i in range(12)] == p
assert [Q.nth(i) for i in range(12)] == q
assert P.primitive()[0] == Q.primitive()[0] == 1
assert s.gcd(P, Q).degree() == 0
fp, fq = (s.Poly(A, x, modulus=13) for A in (P, Q))
assert P.degree() == Q.degree() == fp.degree() == fq.degree() == 11
assert (int(fp.LC()) % 13, int(fq.LC()) % 13) == (9, 6)
left = [4, 0, 2, -6, -1, 0, 2, -1, -3, -1, 4]
right = [-4, -4, -6, 4, 1, 1, 1, 0, -6, 0, -6]
B, D = (s.Poly(sum(k*x**i for i, k in enumerate(row)), x, modulus=13)
        for row in (left, right))
assert B*fp + D*fq == s.Poly(1, x, modulus=13)
print("literal Radau anchored kernel, exact coprime remainder, and mod-13 Bezout PASS")
