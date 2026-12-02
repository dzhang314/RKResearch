#!/usr/bin/env python3
"""Exact scalar receipts for the physical fifth and sixth rows."""
import sympy as s

r, x, w = s.symbols("r x w")
d = 3 - 2 * r
z = (x**2 * (2 * x - 3) + w) / (6 * (r - 1))
y = (x**2 - w) / 2 - z
m = -s.Rational(1, 4) - (r - 1) * (x - 1) / (4 * d)
f = (3 * x - r * (2 * r - 1)) * w - d * x**2 * (3 * r - (2 * r - 1) * x)
assert s.cancel(3 * d * (y + r * d * z - (x - 1) * w / d) + f) == 0
g = s.cancel(12 * d * (y + r**2 * z - x**4 / 4 - w * m))
det = s.factor(s.resultant(f, g, w))
assert s.expand(det - 9 * x**2 * (r - x)**2 * (2 * r - 3) * (x - 1)) == 0
assert s.expand(f.subs(x, 0) + w * r * (2 * r - 1)) == 0
assert s.expand(f.subs(x, 1) - d * (r + 1) * (w - 1)) == 0
assert s.expand(f.subs(x, r) - 2 * r * (2 - r) * (w - r**2 * d)) == 0
assert g.subs({x: 0, r: s.Rational(1, 2)}) == 3 * w / 2
assert s.expand(g.subs({x: 1, r: -1}) + 15 * (w - 1)) == 0
assert g.subs({x: 2, r: 2}) == 0

y, z = y.subs(r, 2), z.subs(r, 2)
q = y + 4 * z - x**4 / 4 - w * (x - 2) / 4
a = -(x - 1) * w - y + 2 * z
assert s.expand(4 * q + (x - 2) * (w + x**2 * (x - 2))) == 0
assert s.simplify(a.subs(x, 2)) == 0
assert s.simplify(z.subs(x, 2) - (4 + w) / 6) == 0
assert s.simplify(y.subs(x, 2) - (4 - 2 * w) / 3) == 0
w6 = x**2 * (2 - x)
assert s.expand(z.subs(w, w6) - x**2 * (x - 1) / 6) == 0
assert s.expand(y.subs(w, w6) - x**2 * (x - 1) / 3) == 0
assert s.expand(a.subs(w, w6) - x**2 * (x - 1) * (x - 2)) == 0
print("EXACT fifth contact determinant:", det)
print("EXACT sixth receiver: (x-2)(W+x^2(x-2)); physical fifth tap x^2(x-1)(x-2)")
