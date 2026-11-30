#!/usr/bin/env python3
"""Exact rank-three early donor identities and fixed origin quartic gate."""
import sympy as s
from itertools import combinations
from math import isqrt, prod

u, y = s.symbols("u y")
d = s.Matrix([[1, u], [2*u/3, u*u]])
actual_donor, a = (d.inv()*s.Matrix([y*y/2, y**3/3])).applyfunc(s.factor)
assert s.cancel(actual_donor-y*y*(3*u-2*y)/(2*u)) == 0
assert s.cancel(a-y*y*(y-u)/u**2) == 0

p = 193
R = [37, 47, 51, 143, 147, 157]
M = [1, -42, 420, -1680, 3150, -2772, 924]
assert all(p % k for k in range(2, isqrt(p)+1))
assert M[-1] % p and len(set(R)) == len(R) == 6
assert all(sum(c*pow(r,j,p) for j,c in enumerate(M)) % p == 0 and r for r in R)
tests=[]
for x in R:
    for four in combinations([y for y in R if y != x],4):
        P=[1]
        for t in four:
            q=[0]*(len(P)+1)
            for i,c in enumerate(P):
                q[i]-=t*c
                q[i+1]+=c
            P=q
        tests.append(sum(c*pow(x,i+2,p)*pow(i+2,-1,p)
                         for i,c in enumerate(P)) % p)
assert len(tests) == 30 and all(tests) and prod(tests)%p == 172
print("exact first-two donor moments and thirty nonzero quartic primitives; product 172 mod193")
