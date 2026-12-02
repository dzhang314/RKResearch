#!/usr/bin/env python3
"""Division-free symbolic certificate for both physical eighth possibilities."""
from sympy import Poly, Rational as Q, cancel, discriminant, integrate, symbols

Y,s,t=symbols("Y s t")
a=s*t*t/(9*(s*s-2*t))
delta=s*s-3*t
G=5*s*s-16*t
c=(4*t-s*s)/(20*delta)
w=s*t/(3*(4*t-s*s))
e=c*10*delta/(3*G)
g=-c*s*t/(9*G)
phi=Y**3-s*Y**2+t*Y-a
f=Y*phi
J=lambda f:integrate(f,Y)
assert not cancel(discriminant(phi,Y)-t*t*delta*delta*G/(9*(s*s-2*t)**2))
R1=(Y-w)*c
R2=(Y-w)*(e*Y+g)
d=(e-c)*Y+g
assert not cancel(R2-Y*R1-(Y-w)*d)
A=(Q(1,5)-4*c)*Y+c*w
B=(Q(1,6)-4*e)*Y**2+(-s/30-s*e-4*g+4*e*w)*Y+g*w
assert not cancel(J(f)-Y*f.diff(Y)*R1-f*A)
assert not cancel(J(Y*f)-Y*f.diff(Y)*R2-f*B)
S=B-Y*A
assert not cancel((J(Y*f)-Y*J(f))-(R2-Y*R1)*Y*f.diff(Y)-f*S)
assert not cancel(A*d-c*S + g/(2*w)*Y*(Y-w))
kappa=(s*s-4*t)**3/(720*delta*G**2)
C=Y*(Y-w)*d*d+(A*d-c*S)*(S-(2*Y-w)*d)
assert not cancel(C-kappa*Y**2*(Y-w)**2)
print("Exact symbolic discriminant and both normalized primitive quotient identities.")
print("The true polar would have d=S=0, contrary to the live Y(Y−w) identity.")
print("For a regular fresh or repeated eighth, the original invariant has the strict nonzero squared-factor residual.")
