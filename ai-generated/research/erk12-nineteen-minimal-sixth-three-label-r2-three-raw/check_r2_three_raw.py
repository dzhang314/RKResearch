#!/usr/bin/env python3
"""Exact early rank-one alias factors for the literal invariant-quartic ERK12 entrance."""

import sympy as s

X, y, c, a, b = s.symbols("X y c a b")
F = X*(X-c)*(a*X+b)
assert s.expand(s.integrate(F, (X,0,c)) + c**3*(a*c+2*b)/12) == 0
P = F.subs(b, -a*c/2)
assert s.expand(s.integrate(P, (X,0,y)) - a*y**2*(y-c)**2/4) == 0
assert s.expand(s.integrate(P, (X,0,c))) == 0
print("literal r2 early scalar line and squared primitive PASS")
