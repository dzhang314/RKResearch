#!/usr/bin/env python3
"""Symbolic next-row obstruction after an unequal late-original return pair."""
import sympy as S

Y, l, m, alpha = S.symbols("Y l m alpha")
q = S.Rational
e = Y**2-Y+q(1, 5)
r = alpha*Y*e
ell = l+m*Y
k = alpha*(q(1, 4)-m)
def J(f):
    v = S.integrate(S.expand(f), Y)
    return v-v.subs(Y, 0)
def eq(a, b):
    assert S.cancel(a-b) == 0

Q0 = S.cancel((J(r)/(alpha*Y)-ell*e))
F4 = S.cancel(alpha*Y*Q0/k)
F5 = S.expand((Y-1)*F4)
eq(S.rem(J(r)/(alpha*Y), e, Y), (1-2*Y)/60)
assert S.Poly(e, Y).gcd(S.Poly((1-2*Y)/60, Y)).degree() == 0
eq(J(F5).subs(Y, 1), 0)
eq(S.LC(S.Poly(F4, Y)), 1)
p = S.expand((Y-1)*r)
eq(J(p).subs(Y, 1), 0)
eq(J(Y*p).subs(Y, 1), 0)
eq(J(J(p)), alpha*Y**3*(Y-1)**3/30)
print("Original pair-blind p and Yp primitives; the repeated-label and polar guards are undivided.")

C = (24*m-7)*Y**2+(24*l-12*m+6)*Y-12*l
Up = (Y-1)*(6*ell/5-Y/10)
Uyp = Y*Up+(Y-1)*C/30
P = (Y-1)*(120*Y**2*m**2+10*Y**2*m-10*Y**2
           +192*Y*l*m+24*Y*l-24*Y*m**2-6*Y*m+9*Y
           +72*l**2-24*l*m-18*l)/(60*k)
field = S.QQ.frac_field(l, m, alpha)
Q0 = S.Poly(Q0, Y, domain=field)
for val, prim in ((r*Up, J(p)), (r*Uyp, J(Y*p)), (r*P, -J(F5))):
    assert S.Poly(S.cancel(val-prim), Y, domain=field).rem(Q0).is_zero
for f in (Up, Uyp, P):
    assert S.Poly(f, Y).degree() <= 3 and f.subs(Y, 1) == 0
print("All literal ratio interpolations agree on the three proper roots and on both copies of 1.")

g = -alpha*Y**3*(Y-1)**2/C
d = Y*(Y-1)*(12*ell-Y)/(2*C)
eq(g*(Uyp-Y*Up), -J(J(p)))
eq(d*F5, J(F5)+g*P)
eq(d*(Y-1)*(g-r)-g*Up+J(p), 30*k*Y**2*(Y-1)**3*F4/C**2)
print("True scalar self and the first marked debt: nonzero 30 k Y^2 (Y-1)^3 F4 / C^2 at every separated receiver.")
