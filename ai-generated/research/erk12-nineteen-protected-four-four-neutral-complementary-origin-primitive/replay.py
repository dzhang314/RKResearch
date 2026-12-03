#!/usr/bin/env python3
"""Exact primitive and integral Bezout receipt; no nonfixed clock is reduced."""
from fractions import Fraction

D = [-1, 20, -120, 300, -330, 132]
L = [100, -1000, 3250, -4235, 1914]
U = [3078209, -23170020, 48282520, -29667000]
V = [31000, -537342, 2429760, -3917760, 2046000]

def product(f, g):
    h = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] += a*b
    return h

lhs, rhs = product(U, D), product(V, L)
assert [a+b for a,b in zip(lhs,rhs,strict=True)] == [21791]+[0]*8

# (D(X)-D(a))/(X-a) = sum_i D_i sum_{k=0}^{i-1} X^{i-1-k} a^k.
# After multiplying by X and integrating from 0 to a, each contribution
# of D_i has degree i+1 in a and denominator i-k+1.
J = [Fraction(0) for _ in range(7)]
for i in range(1, len(D)):
    for k in range(i):
        J[i+1] += Fraction(D[i], i-k+1)
assert J == [0, 0] + [Fraction(c, 10) for c in L]
print("Exact degree-five forward primitive and constant 21791 in the Bezout identity.")
