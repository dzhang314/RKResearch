#!/usr/bin/env python3
"""Exact scalar receipts for the real three-label stationary Radau inlet."""

import sympy as s

t, u, Y = s.symbols("t u Y")
P = 5*t**2 - 22*t*u + 5*u**2
R = t**2 - 6*t*u + u**2
S = t**2 - 4*t*u + u**2
D = (t - 3*u)*(3*t - u)
x = -2*t*u*(t + u)/R
H = Y*(Y**2/3 - (t + u)*Y/2 + t*u)


def eq(lhs, rhs):
    assert s.cancel(lhs - rhs) == 0, (lhs, rhs)


def vanish_mod_p(expr):
    num, _den = s.fraction(s.cancel(expr))
    assert s.rem(num, P, t) == 0, ("not divisible by the forced Radau factor", num)


eq(R + 4*S, P)
vanish_mod_p(x - s.Rational(5, 4)*(t + u))
vanish_mod_p(x*x - 10*t*u)
vanish_mod_p(10*(t/x)**2 - 8*t/x + 1)
vanish_mod_p(10*(u/x)**2 - 8*u/x + 1)

nodes = (t, u, x)


def moment(j):
    return s.factor(sum(y**j / (H.subs(Y, y)*s.prod(y-d for d in nodes if y != d))
                        for y in nodes))


moments = [moment(j) for j in range(5)]
eq(moments[2], -3*(t + u)*R/(t*u*D*S))
eq(4*moments[3] - 3*x*moments[2], -18*P/(D*S))
eq(5*moments[4] - 3*x*x*moments[2], -18*(t + u)*(t**2 - 8*t*u + u**2)*P/(D*R*S))

# Both lower shifted densities give the same factor, rather than extra gates.
for m in (0, 1, 2):
    for j in (1, 2):
        vanish_mod_p((m+j+1)*moments[m+j] - (m+1)*x**j*moments[m])

hull = (Y-1)*(Y**2-s.Rational(4,5)*Y+s.Rational(1,10))
for j in (0, 1):
    eq(s.integrate(Y**j * hull, (Y, 0, 1)), 0)
eq(s.integrate(Y**2 * hull, (Y, 0, 1)), -s.Rational(1,600))

print("stationary Radau tap, exact density moments, and unused next-degree moment PASS")
