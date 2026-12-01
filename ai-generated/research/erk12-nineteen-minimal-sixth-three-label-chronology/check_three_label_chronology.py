#!/usr/bin/env python3
"""Exact scalar receipts for the three-first-residual-label chronology."""

import sympy as s

Y, t, u, x = s.symbols("Y t u x")


def e(a):
    return [a**j for j in range(4)]


def m(a):
    return [a ** (j + 1) / s.Integer(j + 1) for j in range(4)]


def primitive(q):
    antiderivative = s.integrate(q, Y)
    return s.expand(antiderivative - antiderivative.subs(Y, 0))


def equal(lhs, rhs=0):
    assert s.expand(lhs - rhs) == 0, (lhs, rhs)


equal(
    s.Matrix([e(t), e(u), m(t), m(u)]).det(),
    -t**2 * u**2 * (t - u) ** 4 / 24,
)
equal(
    s.Matrix([[1, 1, 1], [t, u, x], [t**2, u**2, x**2]]).det(),
    (u - t) * (x - t) * (x - u),
)

for power in (1, 2):
    h = Y**power * (Y - t) ** 2
    q = h.diff(Y)
    equal(q.subs(Y, t))
    equal(primitive(q).subs(Y, t))
    equal(primitive(q).subs(Y, x), x**power * (x - t) ** 2)
    if power == 2:
        equal(q.subs(Y, 0))

q = (Y - t) ** 2 * (Y - u) ** 2
assert s.degree(q, Y) == 4
equal(q.subs(Y, t))
equal(q.subs(Y, u))
equal(primitive(q).diff(Y), q)
equal(primitive(q).subs(Y, 0))

print("three-label Hermite, Vandermonde, and exact scalar test identities PASS")
