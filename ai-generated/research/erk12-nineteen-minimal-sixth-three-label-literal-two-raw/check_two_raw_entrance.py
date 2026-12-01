#!/usr/bin/env python3
"""Exact scalar receipts for the original two-raw first-five entrance."""

import sympy as s

X, q, y, w = s.symbols("X q y w")
port = [w, 2*q*w/3, q*q*w/2]
assert s.expand(s.Matrix([[port[0], q], [port[1], q*q]]).det() - w*q*q/3) == 0

H = s.Poly(s.diff(X**2*(X-q)**2, X), X)
assert H.nth(0) == 0 and H.degree() == 3
assert s.expand(H.eval(q)) == 0
assert s.expand(sum(H.nth(j)*port[j-1] for j in range(1, 4))) == 0
assert s.expand(s.integrate(H.as_expr(), (X, 0, y)) - y*y*(y-q)**2) == 0
print("literal two-raw determinant and corrected cubic scalar primitive PASS")
