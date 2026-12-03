#!/usr/bin/env python3
"""Exact small arithmetic behind the early-pure charged-zero gates."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from sys import argv
direct = len(argv) == 2 and argv[1] == "direct"
assert len(argv) == 1 or direct


def add(a,b):
    c = [F(0)]*max(len(a),len(b))
    for i,x in enumerate(a):
        c[i] += x
    for i,x in enumerate(b):
        c[i] += x
    return c


def mul(a,b):
    c = [F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c


def ev(a,x):
    if direct:
        return sum(t*x**i for i,t in enumerate(a))
    y = F(0)
    for t in a[::-1]:
        y = y*x+t
    return y


for nodes in (tuple(map(F,(-7,-2,1,4))),tuple(map(F,(-2,1,5,7))),
              (F(-5,3),F(1,7),F(2,3),F(5,8))):
    if direct:
        H = [(-1)**(4-d)*sum(prod(q) for q in combinations(nodes,4-d))
             for d in range(5)]
    else:
        H = [F(1)]
        for t in nodes:
            H = mul(H,[-t,1])
    for t in nodes:
        if direct:
            Q = [(-1)**(3-d)*sum(prod(q) for q in combinations(
                    [a for a in nodes if a!=t],3-d)) for d in range(4)]
        else:
            Q = [sum(H[i]*t**(i-k-1) for i in range(k+1,5))
                 for k in range(4)]
        assert mul(Q,[-t,1]) == H
        for k in range(1,4):
            s = Q[k]
            assert t**(k+1)*s == -sum(H[i]*t**i for i in range(k+1))
print("The exact four-node cardinal coefficients and the anchored degree debit agree.")

# The expressions following substitution are homogeneous quadratics
# in U,V. Check an exact determining set, with both ordered embeddings.
for U,V in ((F(1),F(0)),(F(0),F(1)),(F(1),F(1)),
            (F(1),F(3)),(F(3),F(1)),(F(-2),F(3))):
    a = U+V
    b = U*V
    z = (6*b-a*a)/a
    y = -2*a/3
    if direct:
        e2 = sum(s*t for s,t in combinations((U,V,z,y),2))
    else:
        e2 = b+a*z+y*(a+z)
    assert e2 == 3*b-a*a == -(U*U-U*V+V*V)
for a,b,z in ((F(1),F(2),F(4)),(F(-5),F(2),F(1)),(F(3),F(-7),F(4))):
    for d in (1,2):
        if direct:
            dd = sum(t**(-d)/prod(t-u for u in (a,b,z) if u!=t)
                     for t in (a,b,z))
        else:
            def difference(u,v):
                return (v**(-d)-u**(-d))/(v-u)
            dd = (difference(b,z)-difference(a,b))/(z-a)
        assert dd == (1 if d==1 else 1/a+1/b+1/z)/(a*b*z)
print("Low reciprocal moments: exact degree-two pair sum 3UV-(U+V)^2, strictly negative.")

for v in (F(3),F(-4,7),F(7,4)):
    if direct:
        M = [0]*8
        M[4]=F(1)
        for X in (5,6,7):
            M[X]=v*X*M[X-1]/(X-4)
        vals = [(F(1,X)-F(1,5))*M[X-1]/M[X-2] for X in (6,7)]
    else:
        vals = [(F(1,6)-F(1,5))*5*v,(F(1,7)-F(1,5))*3*v]
    assert vals == [-v/6,-6*v/35] and vals[0]-vals[1] == v/210
print("Later charged-zero actual diagonal pair -v/6 and -6v/35 differs by nonzero v/210.")
