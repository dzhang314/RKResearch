#!/usr/bin/env python3
"""Exact coefficient checks for the ERK16 twelve-quadratic-label exclusion."""
from sympy import Poly, ZZ, diff, gcdex, integrate, legendre, resultant, symbols

X, Z = symbols("X Z")
D = 1430*X**7 - 5005*X**6 + 7007*X**5 - 5005*X**4 + 1925*X**3 - 385*X**2 + 35*X - 1
J = 35*X**3 - 60*X**2 + 30*X - 4
assert Poly(diff(legendre(8, 2*X-1), X), X, domain=ZZ).primitive()[1] == Poly(D, X, domain=ZZ)
assert all(integrate(X**(j+1)*J, (X,0,1)) == 0 for j in range(3))
B = Poly(resultant(D.subs(X,Z), D.subs(X,Z*X), Z), X, domain=ZZ)
J0 = Poly(J, X, domain=ZZ)
assert B.degree() == 49 and B.gcd(J0).as_expr() == 1
p = 101
Bp, Jp = (Poly(P, X, modulus=p) for P in (B,J0))
assert (Bp.degree(),Jp.degree()) == (49,3)
remainder = Poly(-9*X**2 - 2*X - 37, X, modulus=p)
assert Bp.rem(Jp) == remainder
assert Poly(3*X**2-31*X-30, X, modulus=p)*remainder + Poly(50-5*X, X, modulus=p)*Jp == Poly(1, X, modulus=p)
print("Weight-X Jacobi degree 3: all three exact orthogonality moments pass.")
print("Lobatto ratio resultant degree 49: characteristic-zero gcd = 1.")
print("Mod 101: original degrees preserved, exact remainder and Bezout identity verified.")
