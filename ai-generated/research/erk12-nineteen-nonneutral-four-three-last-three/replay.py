#!/usr/bin/env python3
"""Exact original reverse-contact arithmetic; no numerical approximation."""
import sympy as s

r, x, w = s.symbols("r x w")
d = 3 - 2 * r
z = (x**2 * (2 * x - 3) + w) / (6 * (r - 1))
y = (x**2 - w) / 2 - z
m = -s.Rational(1, 4) - (r - 1) * (x - 1) / (4 * d)
a = (3 * x - r * (2 * r - 1)) * w - d * x**2 * (3 * r - (2 * r - 1) * x)
assert s.cancel(3 * d * (y + r * d * z - (x - 1) * w / d) + a) == 0
h = s.cancel(12 * d * (y + r**2 * z - x**4 / 4 - w * m))
assert s.Poly(h, r, x, w).degree(w) == 1
det = s.factor(s.resultant(a, h, w))
assert s.expand(det - 9 * x**2 * (r - x)**2 * (2 * r - 3) * (x - 1)) == 0

assert s.factor(a.subs(x, 0)) == -w * r * (2 * r - 1)
assert s.factor(a.subs({x: 1, w: 0}) - (r + 1) * (2 * r - 3)) == 0
assert s.factor(a.subs({x: r, w: 0}) + 2 * r**3 * (r - 2) * (2 * r - 3)) == 0
assert h.subs({x: 0, r: s.Rational(1, 2)}) == 3 * w / 2
assert h.subs({x: 1, w: 0, r: -1}) == 15
sub = {x: 2, w: 0, r: 2}
assert (y.subs(sub), z.subs(sub)) == (s.Rational(4, 3), s.Rational(2, 3))
assert (y + r**2 * d * z).subs(sub) == -s.Rational(4, 3)
print("EXACT reverse contacts:", det)
print("EXACT interruptions: unit 3W/2; repeat-u 15; repeat-v advance -4/3")
