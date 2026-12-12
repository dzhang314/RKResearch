#!/usr/bin/env python3
"""Quadratic mask taps at the live and dead rows: the 3 by 3 identity."""
from sympy import Matrix,Rational,expand,symbols

z=symbols("z")
N=lambda j:-Rational(1,(j+3)*(j+4))+z*Rational(1,(j+2)*(j+3))
L=lambda j:-z**(j+3)/((j+2)*(j+3))
M=Matrix([[L(j),N(j),N(j+1)] for j in range(3)])
P=20*(1-z)**2*(1-2*z)**2+z*z*(4-5*z)**2
assert expand(1512000*M.det()+z**3*P)==0
print("Moving dead-second mask determinant is the nonvanishing sum-of-squares factor.")
