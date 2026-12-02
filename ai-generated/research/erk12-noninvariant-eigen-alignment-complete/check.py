#!/usr/bin/env python3
"""Exact polynomial replay of the three-live affine elimination."""
from sympy import Rational as Q, cancel, expand, factor, symbols

l,n,k = symbols('lambda nu k')
beta = (n**2/2+k/2-n-k)/(l-1)
alpha = n+k-beta
H = Q(1,3)-(l-1)*(n-1)/(3*(l-2))
U = (n-1)/(2-l)
F = expand(cancel(6*(l-2)*(alpha+l*l*beta-n**3/3-k*H)))
G = expand(cancel(2*(l-2)*(-alpha+l*(l-2)*beta-k*U)))
f1, g1 = F.coeff(k), G.coeff(k)
assert expand(f1-(-3*l*l+5*l+2*(l-1)*n)) == 0
assert expand(g1-(-l*l+l+2*n)) == 0
assert expand(f1*G-g1*F-4*n*(l-2)*(l-n)**2*(n-1)) == 0
assert expand(G.subs(n,0)+k*l*(l-1)) == 0
assert cancel(alpha.subs({k:0,n:0})) == cancel(beta.subs({k:0,n:0})) == 0
print('Exact certificate:', factor(f1*G-g1*F))
print('At nu=0:', factor(G.subs(n,0)))
print('Only normalized denominators: 2, 3, lambda-1, lambda-2; no division by k.')
