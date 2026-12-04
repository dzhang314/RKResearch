#!/usr/bin/env python3
"""Exact clean-prefix Jacobi cubic and primitive conflict."""
from fractions import Fraction as Q
import sys
mode=sys.argv[1]
r3=[-4,30,-60,35]
if mode=="fast":
    for j in range(3):
        assert sum(Q(c,i+j+2) for i,c in enumerate(r3))==0
    for t in map(Q,range(-4,7)):
        u=sum(c*(t**(i+3)/(i+3)-t**(i+2)/(i+2)) for i,c in enumerate(r3))
        v=sum(c*(t**(i+4)/(i+4)-t**(i+3)/(i+3)) for i,c in enumerate(r3))
        assert u==t*t*(t-1)**2*(5*t-2)*(7*t-6)/6
        assert v==t**3*(t-1)**2*(30*t*t-35*t+8)/6
    for x in (Q(2,5),Q(6,7)):
        assert 30*x*x-35*x+8!=0
elif mode=="direct":
    import sympy as s
    x,t=s.symbols("x t")
    w=sum(c*x**i for i,c in enumerate(r3))
    assert w==s.jacobi(3,0,1,2*x-1).expand()
    for j in range(3):
        assert s.integrate(x**(j+1)*w,(x,0,1))==0
    u=s.factor(s.integrate(x*(x-1)*w,(x,0,t)))
    v=s.factor(s.integrate(x*x*(x-1)*w,(x,0,t)))
    assert u==t**2*(t-1)**2*(5*t-2)*(7*t-6)/6
    assert v==t**3*(t-1)**2*(30*t**2-35*t+8)/6
    assert s.factor(s.gcd(u,v))==t**2*(t-1)**2
else:
    raise AssertionError(mode)
print("Fixed degree-three orthogonal polynomial for x dx: 35*x^3 - 60*x^2 + 30*x - 4.")
print("Two refunded proper-pivot primitives have common roots only 0 and 1.")
