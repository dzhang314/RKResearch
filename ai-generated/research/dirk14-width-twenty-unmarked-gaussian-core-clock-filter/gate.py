#!/usr/bin/env python3
"""Exact endpoint Jacobi moment and second-pivot primitive factor."""
from fractions import Fraction as Q
import sys
mode=sys.argv[1]
G=[Q(1,10),-Q(4,5),Q(1)]
if mode=="fast":
    for j in (0,1):
        assert sum(a/Q((i+j+1)*(i+j+2)) for i,a in enumerate(G))==0
    for r in map(Q,range(-4,6)):
        total=sum(a*(r**(i+3)/(i+3)-(1+r)*r**(i+2)/(i+2)+r**(i+2)/(i+1))
                  for i,a in enumerate(G))
        assert total==-r*r*(r-1)**3/20
elif mode=="direct":
    import sympy as s
    x,r=s.symbols("x r")
    g=sum(s.Rational(c.numerator,c.denominator)*x**i for i,c in enumerate(G))
    for j in (0,1):
        assert s.integrate((1-x)*x**j*g,(x,0,1))==0
    assert s.factor(s.integrate(g*(x-1)*(x-r),(x,0,r)))==-r**2*(r-1)**3/20
else:
    raise AssertionError(mode)
print("Normalized primitive-core quadratic: x^2 - 4*x/5 + 1/10.")
print("Second exact primitive gives -r^2*(r-1)^3/20, never zero at a distinct proper second pivot.")
