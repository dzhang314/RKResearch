#!/usr/bin/env python3
from sympy import Rational as Q, cancel, symbols


def zero(expr, message):
    if cancel(expr) != 0:
        raise SystemExit(f"FAIL: {message}")


b, h, x, y, psi, gamma, a, v = symbols("b h x y psi gamma a v")
b18 = h*x/y
h1 = b18-h
M1 = b*x+b18*y
M2 = b*x*x+b18*y*y
delta, ws, xi = M1*M1/M2, M2/M1, -M1/M2
zeta = ws/x
b1 = Q(1,42)+delta-b-b18
zero(b1+b+b18-(Q(1,42)+delta), "left mass")
zero(delta*ws-M1, "first virtual moment")
zero(delta*ws*ws-M2, "second virtual moment")
zero(xi*ws+1, "companion marker")
print("origin moments: literal 1/42, companion delta, and exact marker -1")

r1 = b1*psi+h1*(psi+gamma*xi*y)
rk = b*(psi+gamma*xi*x)+h*(psi+gamma*xi*y)
zero(rk/zeta-delta*(psi-gamma), "companion dual read")
zero(r1+(1-1/zeta)*rk-psi/42, "origin dual read")
zero(r1*a+rk*(a+v*x)-
     (psi*a/42+delta*(psi-gamma)*(a+v*ws)),
     "exact dual pairing against arbitrary affine original reads")
print("calibrated dual rows: virtual origin and companion preserve every affine read pairing")

zero((b+h).subs(b,-h), "lower-marker companion calibration weight")
zero((b*x+h*y).subs(b,-h)-h*(y-x), "lower-marker ghost uses nonzero distinct-read factor")
print("lower specialization: companion effective weight zero, genuine breaking read nonzero")
