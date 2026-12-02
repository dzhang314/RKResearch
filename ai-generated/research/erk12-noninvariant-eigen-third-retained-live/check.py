#!/usr/bin/env python3
"""Exact symbolic check of the scaled third-retained-row algebra."""
from sympy import Rational as Q, cancel, expand, factor, symbols

lam, y, q, m = symbols("lambda y q m")

def zero(a):
    assert cancel(a) == 0, cancel(a)

u = (Q(1, 2) - lam) / (1 - lam)
v = Q(1, 2) / (1 - lam)
zero(u + v - 1)
zero(u + lam * v - Q(1, 2))
nd = -u + lam * (lam - 2) * v
zero(nd + (1 + lam) / 2)
forced_q = lam * (lam - 1) / 2
zero((q - 1) / (2 - lam) - nd - (q - forced_q) / (2 - lam))
end = Q(1, 3)
penult = (-lam ** 2 + 3 * lam - 3) / (3 * (lam - 2))
interpol = end + (forced_q - 1) / (lam - 1) * (penult - end)
actual = u + lam ** 2 * v
zero(interpol - (3 - lam ** 2) / 6)
zero(actual - (1 - lam) / 2)
zero(actual - interpol - lam * (lam - 3) / 6)
assert expand(forced_q.subs(lam, 3)) == 3
zero(sum((-1)**r * comb * m / (m+r) for r, comb in enumerate([1,3,3,1]))
     - 6/((m+1)*(m+2)*(m+3)))
print('Exact identities verified; excluded denominators: 2, 3, y, 1-lambda, 2-lambda.')
print('Scaled obstruction:', factor(actual-interpol), '; lambda=3 gives q=3.')
