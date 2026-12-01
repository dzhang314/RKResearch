#!/usr/bin/env python3
"""Exact two-site raw product and actual opener cancellation."""

import sympy as s

a,b,p,d,z = s.symbols("a b p d z")
assert s.expand(a*b*b+b*(-a)**2-a*b*(a+b)) == 0
assert s.cancel(1+(-z)/z) == 0
assert s.expand(s.integrate((s.Symbol("X")*(s.Symbol("X")-p)*(s.Symbol("X")-p/2)),
                          (s.Symbol("X"), 0, d))-d**2*(d-p)**2/4) == 0
print("invariant-quartic exact raw product and stalled opener PASS")
