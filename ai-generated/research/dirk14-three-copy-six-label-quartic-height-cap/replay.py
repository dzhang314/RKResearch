#!/usr/bin/env python3
"""Original quartic-height return cap in every six-label chronology."""
import sympy as S

Y, a, b, u, p, q = S.symbols("Y a b u p q")
def J(P):
    v = S.integrate(S.expand(P), Y)
    return v-v.subs(Y, 0)
def eq(L, R):
    assert S.cancel(L-R) == 0

G = Y**3*(Y-1)**2
R = G*(p+q*Y)
eq(Y*(Y-1)*S.diff(R,Y,2)+(2-3*Y)*S.diff(R,Y)-12*R, -(7*p+4*q)*G)
R0 = Y**3*(Y-1)**3
eq(Y*(Y-1)*S.diff(R0,Y,2)+(2-4*Y)*S.diff(R0,Y)-6*R0, 0)
P = G*(1-S.Rational(7,4)*Y)
r = S.diff(P,Y,2)
a4 = S.Poly(r,Y).nth(4)
assert S.Poly(r,Y).gcd(S.Poly(J(r),Y)).as_expr() == Y
U = (Y-1)*(a+b*Y)
F6 = S.cancel((J(r)-U*r)/(-b*a4))
eq(J(Y**2*r-a4*F6),(Y**2-U/b)*J(r)+((1+S.diff(U,Y))/b-2*Y)*P)
print("Undivided third primitive, both multiplicity shapes and proper-height divisor checked.")

R4 = S.cancel(F6/(Y*(Y-1)))
D = 35*u**3-60*u**2+30*u-4
av = u*(7*u**2-8*u+2)/D-b*u
eq(R4.subs({a:av,Y:u},simultaneous=True),0)
Q3, rem = S.div(R4,Y-u,Y)
eq(rem.subs(a,av),0)
Q3 = S.cancel(Q3.subs(a,av))
K = S.QQ.frac_field(u,b)
def lead(H):
    H = S.Poly(H,Y,domain=K)
    I = S.Poly(r,Y,domain=K).invert(H)
    ans = (S.Poly(-J(Y*H.as_expr()),Y,domain=K)*I).rem(H)
    return ans.nth(H.degree()-1)
eq(lead((Y-1)*Q3)+5*b/(4*a4),(u-1)**2/(3*D))
eq(lead(Q3)+b/a4,(u-1)**2/(9*D))
print("Both original chronological omissions fail by the exact (u-1)^2 debt.")
