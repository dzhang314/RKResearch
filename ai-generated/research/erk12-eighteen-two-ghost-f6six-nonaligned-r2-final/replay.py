#!/usr/bin/env python3
"""Exact integer interpolation for the portable cleared third-row gates."""
from itertools import product

def f(s, x, z):
    d = 2-s
    return 2*d*x**3-2*z*(d+(s-1)*(x-1))-3*d*(1+s)*(x*x-z)+6*d*s*(x-z)

def g(s, x, z):
    d = 2-s
    return 2*(x-1)*z-2*d*s*(x-z)-d*(1-s)*(x*x-z)

# Separate degrees ≤ 4, 4, 1 in s, x, z suffice for exact interpolation.
rows = range(-2, 5)
for s, x, z in product(rows, rows, range(2)):
    fz, gz = f(s, x, 1)-f(s, x, 0), g(s, x, 1)-g(s, x, 0)
    assert fz*g(s, x, z)-gz*f(s, x, z) == 4*x*(x-s)**2*(s-2)*(x-1)
for s, z in product(rows, range(2)):
    assert g(s, 0, z) == -s*(s-1)*z
    assert f(s, 1, z) == (s-2)*(3*s-1)*(z-1)
    assert g(s, 1, z) == -(s-2)*(s+1)*(z-1)
print("PASS: exact third-row coefficient eliminant and both guarded specializations")
