"""Grouped SDIRK10: exclude a zero first live label. Run Python 3 + SymPy."""
from pathlib import Path
from runpy import run_path

import sympy as s

if not __debug__:
    raise RuntimeError("Assertions are part of this certificate.")

prior = run_path(str(Path(__file__).with_name("sdirk16-old-second.py")))
from witness import Ball, dot, hull, peval, shift
b, z, k, N0, Z0, det, eq, num, gate, boxes, quadratic, one, zero, m = (
    prior[key] for key in "b z k N0 Z0 det eq num gate boxes quadratic one zero m".split())
r0 = b**3-6*b*b+12*b-4
eq(N0[2].coeff(k), b**3*r0/6)
prior["coprime"](r0, s.resultant(N0[2].subs(k, 0), Z0, z))
P = s.Poly(s.exquo(prior["E0"], b**11*r0**2, b), b)
assert P.degree() == 9
L = s.rem(s.resultant(N0[1], N0[2], k), Z0, z)
assert s.degree(L, z) == 1
prior["coprime"](L.coeff(z), P.as_expr())


def value(f, x, y):
    scale, g = s.Poly(f, b, z, domain=s.QQ).clear_denoms(convert=True)
    return sum(int(c)*x**i*y**j for (i, j), c in g.terms())/int(scale)


def check(w, bits):
    assert not w.contains0() and min(abs(w.lo), abs(w.hi)) >= Ball.unit >> bits


for t in boxes(P, 5):
    a = 3+2*(t-1)/(t*t-4*t+2)
    u = -value(L.subs(z, 0), t, zero)/value(L.coeff(z), t, zero)
    tap = -value(N0[2].subs(k, 0), t, u)/value(N0[2].coeff(k), t, u)
    h = hull([t])
    rows = [[-shift(h, w), -shift([zero]+h, w)] for w in (t, zero, u)]
    rows[2][0] -= tap*t
    check(det(rows[:2]), 8)
    tail = [det([r+[w**j] for w, r in zip((t, zero, u), rows)]) for j in range(5)]
    F = quadratic(lambda T: gate(T, tail))
    for old in (one, a, t):
        check(peval(F, old), 12)
    B = hull([zero, u, one, a, t])
    affine = [dot(m[1:], B), -dot(m, B)]
    check(det([F, affine+[zero], [zero]+affine]), 8)
print("Exceptional first live zero: all five real candidates excluded.")
