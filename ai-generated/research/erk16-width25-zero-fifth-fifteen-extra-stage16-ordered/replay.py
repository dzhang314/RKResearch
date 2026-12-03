#!/usr/bin/env python3
"""Exact two-second-difference determinant at the stage-sixteen tail."""
from sympy import Matrix, Poly, Rational, symbols

T=symbols("T")
rows=[Matrix([[(n+3)*(n+2)*T**n,(n+3)*T**n]]) for n in range(1,5)]
M=Matrix.vstack(rows[2]-2*rows[1]+rows[0],rows[3]-2*rows[2]+rows[1])
q=21*T**2-28*T+10
assert Poly(M.det()+2*T**3*(T-1)**2*q,T).is_zero
assert Poly(q-21*(T-Rational(2,3))**2-Rational(2,3),T).is_zero
print("exact two-second-difference determinant: -2 T^3 (T-1)^2 (21 T^2-28 T+10)")
print("ordered-field contradiction: 21 (T-2/3)^2 + 2/3 is strictly positive")
