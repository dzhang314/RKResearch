#!/usr/bin/env python3
"""Exact affine-head third receiver and raw receiver discrepancies."""
import sympy as S

u, v = S.symbols('u v')
Q = S.Rational
f = lambda x: x*(x-Q(2, 3))
g = lambda x: x*x*(x-1)/3
P = lambda x: x*(x-1)*(x-Q(1, 2))
J = lambda x: x*x*(x-1)**2/4
r2 = -4/(u*u*(u-1))
L = r2*u*u*(Q(3, 2)-u)
R = 2*L
n21 = -4/R
sigma = n21/(u-1)
H = 4*u*v-6*u-3*v*v+4*v
r3 = S.factor((-L+3*(v-1)/(u-Q(1, 2)))/(v*v*H/(2*(2*u-1))))
n32 = S.factor((r3*J(v)+(v-1))/(r2*P(u)))
n31 = S.factor(3*(r3*g(v)-n32*r2*f(u))/R)
assert S.cancel(n31+n32-sigma*(v-1)+3*(u-v)**2*(v-1)/((2*u-3)*H)) == 0
x = S.factor(1+L*(u-Q(1, 2))/3)
assert S.cancel(x-u*(4*u-5)/(3*(u-1))) == 0
n32 = S.factor((x-1)/(r2*P(u)))
n31 = S.factor(-3*n32*r2*f(u)/R)
assert S.cancel(n31+n32-sigma*(x-1)+u*(u-2)/(3*(u-1))) == 0
print('EXACT: fixed and raw third reverse affine defects, and raw normalized clock')
