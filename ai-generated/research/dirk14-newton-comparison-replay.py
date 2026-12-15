#!/usr/bin/env python3
"""Symbolic scalar identities in the DIRK14 Newton comparison; requires SymPy."""
from sympy import cancel, symbols
K, S, E, a, b = symbols('K S E h1 h2')
# K=j+D; S,E are the first two elementary sums of the Newton nodes.
rho = (S+a)/(K-1)
A, B = -S-a, E-b+(S+a)*a
assert cancel(a/K + A/(K-1) + (S+rho)/K) == 0
mismatch = b/K + A*a/(K-1) + B/(K-2) - (E+S*rho)/K
assert cancel(K*(K-2)*mismatch - ((K-1)*rho**2 - (S**2-2*E+2*b-a**2))) == 0
n, x, r = symbols('n x r')
# n=D+1. The second equation forces a zero weighted variance.
assert cancel((n*r**2+x**2) - (n*r+x)**2/(n+1) - n*(x-r)**2/(n+1)) == 0
print('PASS: Newton leading and second moments, weighted variance.')
