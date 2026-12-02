#!/usr/bin/env python3
"""Exact four-row rational identities and every oriented fixed-root triple."""
from itertools import permutations
from math import prod
import sympy as S

u, v, w = S.symbols('u v w')
R = S.Rational
f = lambda x: x*(x-R(2, 3))
g = lambda x: x*x*(x-1)/3
P = lambda x: x*(x-1)*(x-R(1, 2))
J = lambda x: x*x*(x-1)**2/4
K0 = 3*u*(1-u)
r2 = -4/(u*u*(u-1))
Lu, Lv = r2*u*u*(R(3, 2)-u), 3*(v-1)/(u-R(1, 2))
L = lambda x: S.factor(((v-x)*Lu+(x-u)*Lv)/(v-u))
r1 = S.factor(2*L(1))
n21 = -4/r1
n32 = S.factor((v-1)/(r2*P(u)))
n31 = S.factor(-3*n32*r2*f(u)/r1)
theta = S.factor(n32*(u-1)/((v-1)*(v-u)))
H = 4*u*w-6*u-3*w*w+4*w
H0 = S.factor(3*g(w)-w*w/2+K0*J(w)/P(u))
assert S.cancel(H0-w*w*H/(2*(2*u-1))) == 0
r4 = S.factor((-L(w)-K0*(w-1)/P(u))/H0)
n42 = S.factor((r4*J(w)+(w-1))/(r2*P(u)))
n41 = S.factor(3*(r4*g(w)-n42*r2*f(u))/r1)
n43 = S.factor((theta*(w-1)*(w-u)-n42*(u-1))/(v-1))


def interp(a, b, c):
    return (a*(w-u)*(w-v)/((1-u)*(1-v)) +
            b*(w-1)*(w-v)/((u-1)*(u-v)) +
            c*(w-1)*(w-u)/((v-1)*(v-u)))


F = u*u*w+u*u-4*u*w+u+w
E1 = n41+n42+n43-interp(0, n21, n31+n32)
E2 = n41*r1+n42*r2*u**4-r4*w**5/5-interp(-r1/5, -4-r2*u**5/5, n31*r1+n32*r2*u**4)
assert S.cancel(E1+3*(u-w)*(v-w)*(w-1)*F/(2*(u-2)*(2*u-1)*(v-1)*H)) == 0
assert S.cancel(E2-2*u*(u-w)*(v-w)*(w-1)*F/(5*(u-1)*(u-v)*(2*u-1)*H)) == 0


def D(x):
    return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1


for p, want_roots, want_product in (
    (113, [7, 21, 57, 93, 107], (106, 112)),
    (181, [52, 81, 91, 101, 130], (43, 75)),
):
    assert 132 % p != 0
    roots = [i for i in range(p) if D(i) % p == 0]
    assert roots == want_roots and len(roots) == len(set(roots)) == 5 and 0 not in roots
    vals = []
    for a, b, c in permutations(roots, 3):
        U, W = b*pow(a, -1, p) % p, c*pow(a, -1, p) % p
        vals.append(((4*U*W-6*U-3*W*W+4*W) % p,
                     (U*U*W+U*U-4*U*W+U+W) % p))
    assert len(vals) == 60 and all(h and f for h, f in vals)
    assert tuple(prod(t[i] for t in vals) % p for i in range(2)) == want_product
    print(f'EXACT: prime {p}, 60 distinct triples, H/P products {want_product}')
print('EXACT: both symbolic fourth-row residuals factor by the same fixed P')
