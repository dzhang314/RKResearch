#!/usr/bin/env python3
"""Exact rational early-moment sample and twelve real root-choice products."""
from fractions import Fraction as F
from itertools import permutations
from math import isqrt

D = 1059


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def neg(a):
    return -a[0], -a[1]


def sub(a, b):
    return add(a, neg(b))


def mul(a, b):
    return a[0]*b[0]+D*a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def scal(a, i):
    return a[0]*i, a[1]*i


def const(a):
    return F(a), F(0)


def pair_eval(f, x):
    u = const(0)
    for a in reversed(f):
        u = add(mul(u, x), const(a))
    return u


def j(f, shift):
    return sum(a/F(i+shift+1) for i, a in enumerate(f))


W = [F(4,231), -F(10,33), F(130,99), -F(155,77), F(1)]
assert j(W, 1) == j(W, 2) == 0
assert isqrt(D) == 32 and 32**2 < D < 33**2
roots = [const(F(1,3)), const(F(2,3)), (F(39,77),-F(1,77)), (F(39,77),F(1,77))]
assert all(pair_eval(W, x) == const(0) for x in roots)
prod = const(1)
for c, t in permutations(roots, 2):
    u = sub(const(-W[3]), add(c,t))
    v = sub(sub(const(W[2]), mul(add(c,t),u)), mul(c,t))
    val = add(mul(c,sub(mul(u,u),scal(v,6))),mul(u,v))
    assert val != const(0)
    prod = mul(prod, val)
assert prod == const(F(-499129281184274744587681792, 698474856919871534764854452487773607))
for j0 in range(2, 5):
    u = [F(6*(j0-1),(j0+2)*(j0+3)), F(-12*j0,(j0+2)*(j0+3))]+[F(0)]*(j0-2)+[F(1)]
    assert j(u,1) == j(u,2) == 0
print("three fixed moment-kernel basis rows; four exact roots; twelve nonzero chronological choices")
print(prod[0])
