#!/usr/bin/env python3
"""Exact rational checks for the fixed Jacobi slope in the analytic proof."""
from fractions import Fraction
from math import comb

D = [1, -27, 225, -825, 1485, -1287, 429]
L7 = [(-1)**(7+k)*comb(7,k)*comb(7+k,k) for k in range(8)]
assert [k*L7[k] for k in range(1, 8)] == [56*d for d in D]


def ev(f, x):
    v = 0
    for z in reversed(f):
        v = x*v+z
    return v


def mul(f, g):
    h = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] += a*b
    return h


def add(*fs):
    return [sum(f[i] for f in fs if len(f)>i) for i in range(max(map(len,fs)))]


def diff(f):
    return [i*f[i] for i in range(1, len(f))]


assert add(L7, mul([0,1,-1],diff(D)), mul([1,-2],D)) == [0]*8
assert add(mul([0,1,-1],diff(diff(D))), mul([2,-4],diff(D)),
           [54*d for d in D]) == [0]*7
assert all((j+1)*(j+2)*(D+[0])[j+1]+(54-j*(j+3))*D[j] == 0
           for j in range(7))

brackets = ((6,7),(20,21),(39,40),(60,61),(79,80),(93,94))
assert all(0<a<b<100 for a,b in brackets)
assert all(b<c for (_,b),(c,_) in zip(brackets,brackets[1:]))
signs = []
for a,b in brackets:
    vals = tuple(ev(D,Fraction(t,100)) for t in (a,b))
    assert vals[0]*vals[1] < 0
    signs.append(tuple('+' if r > 0 else '-' for r in vals))
print("L7 derivative and Jacobi slope: exact integer polynomial identities.")
print(f"Six disjoint proper brackets /100: {brackets}; signs {tuple(signs)}.")
