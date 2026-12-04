#!/usr/bin/env python3
"""Check the signed coefficient comparisons in the written Hermite proof."""
from sympy import Poly, cancel, diff, expand, symbols

X, xi, xj, x3, x4, t, g = symbols("X xi xj x3 x4 t g")
L3 = (X-xi)*(X-xj)*(X-x3)
B3 = (X-xj)**2*(X-x3)
B4zero = (X-xj)**2*(X-x3)**2
def ratio(B):
    return cancel(-diff(B,X).subs(X,xi)/B.subs(X,xi))
assert cancel(ratio(B3) + 2/(xi-xj) + 1/(xi-x3)) == 0
assert cancel(ratio(B4zero) + diff(L3,X,2).subs(X,xi)/diff(L3,X).subs(X,xi)) == 0

# Formula (4) at any double site. This avoids any use of a zero clock here.
Lprime = symbols("Lprime")
xn = symbols("xn")
A = (xi**2-2*t*(xi-xn)*xi)/(g*Lprime)
B = -t*(xi-xn)*xi**2/(g*Lprime)
assert cancel(A/B - (2/xi-1/(t*(xi-xn)))) == 0
assert cancel((A/B).subs(xn,0) - (2-1/t)/xi) == 0
assert cancel((A/B-ratio(B3)).subs(xn,x3)*(xi-x3)
              -(1+2*(xi-x3)/xi+2*(xi-x3)/(xi-xj)-1/t)) == 0
u,v,w,d = symbols("u v w d")
P = X**3+u*X**2+v*X+w
identity = Poly(X*diff(P,X,2)-d*diff(P,X),X)
assert identity.nth(2) == 6-3*d
assert expand(identity.as_expr().subs(d,2)) == -2*u*X-2*v
expected = 1+2*(xi-x3)/xi+2*(xi-x3)*(1/xi-1/(xi-x3))
assert cancel(expected-(3-4*x3/xi)) == 0
print("Both Hermite ratios, the zero-clock cubic identity, and the algebraic contradiction signs checked exactly.")
