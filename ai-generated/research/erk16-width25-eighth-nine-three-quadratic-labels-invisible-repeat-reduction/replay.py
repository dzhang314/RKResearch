#!/usr/bin/env python3
"""Exact rank-three minor for the before-first-live repeated ghost pair."""
from sympy import Integer, Matrix, Rational, factor, symbols

t = symbols("t")
first = [[Rational(1,k+j+2)-t*Rational(1,k+j+1) for k in range(3)] for j in (1,2)]
repeat = [-t**(k+3)/Integer((k+2)*(k+3)) for k in range(3)]
minor = Matrix(first+[repeat]).det()
expected = -t**3*(t-1)**2*(5*t**2-6*t+2)/7200
assert factor(minor-expected)==0
assert (-6)**2-4*5*2 == -4
print("Three actual stopped moments: exact normalized minor -t^3(t-1)^2(5t^2-6t+2)/7200.")
print("The real quadratic factor has discriminant -4.")
