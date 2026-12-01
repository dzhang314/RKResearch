#!/usr/bin/env python3
"""Exact primitive guards for the general physical Radau capture."""

import sympy as s

y, t, u = s.symbols("y t u")


def J(f):
    antiderivative = s.integrate(f, y)
    return s.expand(antiderivative - antiderivative.subs(y, 0))


def eq(a, b):
    assert s.cancel(a-b) == 0, (a, b)


Q = (y-t)*(y-u)
H = J(Q)
J2 = J(H)
J3 = J(J2)
eq(J2, y*H-J(y*Q))
eq(J2.subs(y, t), t**3*(4*u-t)/12)
eq(J3.subs(y, t), t**4*(5*u-t)/40)
eq(J2.subs(y, u), u**3*(4*t-u)/12)
eq(J3.subs(y, u), u**4*(5*t-u)/40)
eq(J3.subs(y, t).subs(t, 4*u), (4*u)**4*u/40)
eq(J3.subs(y, u).subs(u, 4*t), (4*t)**4*t/40)

x = -2*t*u*(t+u)/(t*t-6*t*u+u*u)
P = 5*t*t-22*t*u+5*u*u
for expression in (x-5*(t+u)/4, x*x-10*t*u):
    numerator, denominator = s.fraction(s.cancel(expression))
    assert denominator != 0 and s.rem(numerator, P, t) == 0

print("general Radau capture: exact protected nonvanishing and true upper primitive PASS")
