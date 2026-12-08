#!/usr/bin/env python3
"""Exact denominator-safe split-prime norms for the two low-fit contacts."""
from itertools import combinations, permutations
from math import isqrt
import sys

D = (1, -27, 225, -825, 1485, -1287, 429)
DIRECT = "direct" in sys.argv[1:]

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def value(P, x, p):
    s = 0
    for u in reversed(P):
        s = (s*x + u) % p
    return s

def multiply(A, B, p):
    R = [0] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            R[i+j] = (R[i+j]+a*b) % p
    return R

def factor(rs, p):
    P = [1]
    for x in rs:
        P = multiply(P, [-x,1], p)
    assert P[-1] == 1
    return P

def split(p):
    assert prime(p) and D[-1] % p
    R = [r for r in range(p) if value(D,r,p) == 0]
    assert len(R) == 6 and 0 not in R and 1 not in R
    assert factor(R,p) == [(c*pow(D[-1],-1,p))%p for c in D]
    assert all(d % p for d in range(1, 10))
    return R

def I(P, a, z, j, p):
    # Integral from 0 to z of x^(j+1) (x-a) P(x).
    if DIRECT:
        return sum(c * (pow(z,i+j+3,p)*pow(i+j+3,-1,p)
                       -a*pow(z,i+j+2,p)*pow(i+j+2,-1,p))
                   for i,c in enumerate(P)) % p
    F = multiply(P, [0]*(j+1)+[-a,1], p)
    J = [0]+[(c*pow(i+1,-1,p))%p for i,c in enumerate(F)]
    return value(J,z,p)

p = 1237
R = split(p)
N, prod = 0, 1
for a in R:
    available = [0]+[r for r in R if r != a]
    for k in range(5):
        for rs in combinations(available,k):
            P = factor(rs,p)
            v = I(P,a,a,0,p)
            N += 1
            assert v != 0, (a,rs)
            prod = prod*v % p
assert (N,prod) == (342,902)
print(f"Fixed divisor same-diagonal contacts: {N}; split prime {p}; product {prod}.")

p = 2591
R = split(p)
N, prod = 0, 1
for a,b in permutations(R,2):
    available = [0]+[r for r in R if r not in (a,b)]
    for k in range(4):
        for rs in combinations(available,k):
            P = factor(rs,p)
            v = (I(P,a,a,0,p)*I(P,a,b,1,p)-I(P,a,a,1,p)*I(P,a,b,0,p))%p
            N += 1
            assert v != 0, (a,b,rs)
            prod = prod*v % p
assert (N,prod) == (780,627)
print(f"Affine low-fit two-contact determinants: {N}; split prime {p}; product {prod}.")
