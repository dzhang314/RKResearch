#!/usr/bin/env python3
"""Exact finite split-fibre check for the two rooted chronology seams."""
from functools import reduce
from itertools import permutations
from math import prod

M = 251
def inv(x):
    assert x % M
    return pow(x, -1, M)
def mul(f, g):
    h = [0] * (len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] = (h[i+j]+a*b) % M
    return h
def hull(xs):
    return reduce(mul, ([-x,1] for x in xs), [1])
def integral(f):
    return [0]+[a*inv(i+1) % M for i,a in enumerate(f)]
def value(f,x):
    return sum(a*pow(x,i,M) for i,a in enumerate(f)) % M

roots = [x for x in range(M) if value([1,-14,56,-84,42], x)==0]
assert roots == [15, 94, 158, 237]
rows = [[],[]]
for p,w,d,e in permutations(roots):
    t = p*inv(2) % M
    assert t not in (0,1,p,w,d,e) and w != 0
    k = -w*w*(w-p)*inv(t**3) % M
    J = integral(hull([0,t,p,w]))
    def ell(f):
        return ((p-w)*value(f,t)+(w-t)*value(f,p)*inv(-4)
                +(t-p)*value(f,w)*inv(k)) % M
    def integ(f):
        return value(integral(mul(f,J)),1)
    for branch, cuts in enumerate(([d,e,1],[0,e,1])):
        F = hull(cuts); G = [0]+F
        rows[branch].append((ell(F)*integ(G)-ell(G)*integ(F))%M)
assert all(len(row)==24 and min(row)>0 for row in rows)
print('prime, complete split roots:', M, roots)
for label, row in zip(('exceptional interior','exceptional origin'),rows):
    print(label, '24 determinant receipts:',row,'product:',prod(row)%M)
