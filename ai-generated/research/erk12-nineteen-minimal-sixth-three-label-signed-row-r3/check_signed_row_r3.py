#!/usr/bin/env python3
"""Exact normalized signed-quadratic scalar discrepancy and its literal late gates."""

import sympy as s

t, u, y = s.symbols("t u y")
R = t*t - 6*t*u + u*u
S = t*t - 4*t*u + u*u
D = (t-3*u)*(3*t-u)
x = -2*t*u*(t+u)/R
q = (y-t)*(y-u)


def exacteq(lhs, rhs):
    assert s.cancel(lhs-rhs) == 0, (lhs, rhs)


def J(p):
    a = s.integrate(p, y)
    return s.expand(a-a.subs(y, 0))


H = J(q)
J2, J3 = J(H), J(J(H))
J4 = J(J3)


def itp(p, nodes):
    return s.factor(sum((p/H).subs(y, a)
                        * s.prod((y-b)/(a-b) for b in nodes if b != a)
                        for a in nodes))


I2 = itp(J2, (t, u))
I3 = itp(J3, (t, u, x))
exacteq(I2.subs(y, 0), t*u*(t+u)/(2*D))
exacteq(
    J3*I2-J2*I3,
    -y**2*(y-t)*(y-u)*(R*y+2*t*u*(t+u))**2/(80*D*S),
)
exacteq(I2.subs(y, x), (J2/H).subs(y, x))
assert [s.degree(p, y) for p in (H, J2, J3, J4)] == [3,4,5,6]
exacteq(12*J2/y**2, y*y-2*(t+u)*y+6*t*u)
exacteq(120*J3/y**3, 2*y*y-5*(t+u)*y+20*t*u)
exacteq(s.resultant(s.cancel(J2/y**2), s.cancel(J3/y**3), y),
        -t*u*(5*t*t-22*t*u+5*u*u)/1036800)

a, b, z = s.symbols("a b z")
J4s = y**6/360-a*y**5/120+b*y**4/24
exacteq(J4s.subs({y:z, a:4*z/5, b:z*z/10}), z**6/3600)

print("physical-13 signed weighted row: factored double-node gate and fourth primitive PASS")
