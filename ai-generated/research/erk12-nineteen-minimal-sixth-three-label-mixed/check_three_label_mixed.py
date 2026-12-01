#!/usr/bin/env python3
"""Exact arithmetic receipts for the true three-label mixed clock law."""

import sympy as s

t, u, x, y = s.symbols("t u x y")


def equal(a, b=0):
    assert s.cancel(a - b) == 0, (a, b)


Q = (y - t) * (y - u)
H = y * (y**2 / 3 - (t + u) * y / 2 + t * u)
H1 = y**2 * (y**2 / 4 - (t + u) * y / 3 + t * u / 2)
equal(H.diff(y), Q)
equal(H1.diff(y), y * Q)
equal(H.subs(y, 0))
equal(H1.subs(y, 0))
equal(H.subs(y, t), t**2 * (3 * u - t) / 6)
equal(H.subs(y, u), u**2 * (3 * t - u) / 6)

rt = s.cancel((H1 / H).subs(y, t))
ru = s.cancel((H1 / H).subs(y, u))
I = ((x - u) * rt + (t - x) * ru) / (t - u)
R = t**2 - 6 * t * u + u**2
S0 = t**2 - 4 * t * u + u**2
equal(
    H1.subs(y, x) - H.subs(y, x) * I,
    x * (x - t) * (x - u) * (R * x + 2 * t * u * (t + u))
    / (4 * (t - 3 * u) * (3 * t - u)),
)
X = -2 * t * u * (t + u) / R
equal(
    H.subs(y, X),
    -4 * t**2 * u**2 * (t - 3 * u) * (t + u) * (3 * t - u) * S0
    / (3 * R**3),
)
pt, pu, px = [s.factor(1 / H.subs(y, z)) for z in (t, u, X)]
equal(pu - pt, 6 * (t - u)**3 / (t**2 * u**2 * (t - 3 * u) * (3 * t - u)))
a = (px * X - ((X - u) * pt * t + (t - X) * pu * u) / (t - u)) / (pu - pt)
equal(a * (u - t) / ((X - t) * (X - u)), R / (4 * S0))

print("original three-label clock law and next actual tap PASS")
