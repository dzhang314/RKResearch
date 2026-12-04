#!/usr/bin/env python3
"""Exact coefficient checks for the ERK16 eleven-quadratic-label exclusion."""
from sympy import Poly, Rational, integrate, symbols

X, A = symbols("X A")
J = 35*X**3 - 60*X**2 + 30*X - 4
left = Poly(integrate(X*(X-1)*J, (X,0,A)), A)
right = Poly(integrate(X**2*(X-1)*J, (X,0,A)), A)
assert left.as_expr() == Poly(A**2*(A-1)**2*(5*A-2)*(7*A-6)/6,A).as_expr()
assert right.as_expr() == Poly(A**3*(A-1)**2*(30*A**2-35*A+8)/6,A).as_expr()
assert left.gcd(right).monic() == Poly(A**2*(A-1)**2,A,domain="QQ")
mean = Rational(60,3*35)
assert mean == Rational(4,7) and J.subs(X,mean) == Rational(4,49)
print("The two integrated polynomials have monic gcd A^2(A-1)^2.")
print("The Jacobi cubic at its mean 4/7 is 4/49, hence has no reflection symmetry.")
