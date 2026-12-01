#!/usr/bin/env python3
"""Exact one raw-port Hermite test including arbitrary signs."""

import sympy as s

X, c, x = s.symbols("X c x")
H = s.Poly(s.diff(X**2*(X-c)**2, X), X)
assert H.degree() == 3 and H.nth(0) == 0
assert s.expand(H.eval(c)) == 0
assert s.expand(sum(H.nth(k)*c**(k+1)/s.Integer(k+1) for k in (1,2,3))) == 0
assert s.expand(s.integrate(H.as_expr(), (X,0,x))-x*x*(x-c)**2) == 0
print("literal escaping-quartic one port scalar replay PASS")
