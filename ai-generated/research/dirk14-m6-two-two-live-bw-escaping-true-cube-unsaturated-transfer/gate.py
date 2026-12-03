#!/usr/bin/env python3
"""Exact rational controls for selected multiplication, not a tableau census."""
from fractions import Fraction as F
from itertools import product
import sys

direct = sys.argv[1:] == ["direct"]
assert sys.argv[1:] in (["fast"], ["direct"], [])

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def power(u,n):
    return [x**n for x in u]

def rank(M):
    M = [list(map(F,r)) for r in M]
    r = 0
    for j in range(len(M[0])):
        i = next((i for i in range(r,len(M)) if M[i][j]), None)
        if i is None:
            continue
        M[r],M[i] = M[i],M[r]
        p = M[r][j]
        M[r] = [x/p for x in M[r]]
        for i in range(len(M)):
            if i != r:
                q = M[i][j]
                M[i] = [x-q*y for x,y in zip(M[i],M[r])]
        r += 1
    return r

def matmul(basis,b):
    return [[dot(b,[x*y for x,y in zip(u,v)]) for v in basis] for u in basis]

num = 0
for a,b,omega in product([-5,-3,2,7], [-3,-1,1,4], [-2,3]):
    if a == b or a+b == 0:
        continue
    a,b,omega = map(F,(a,b,omega))
    weights = [F(13,56),a,b,-4*a*b/(a+b)]
    d = [0,1,1,-2]
    basis = [[1,0,0,0],[0,1,0,F(1,2)],[0,0,1,F(1,2)]]
    v = [0,omega,omega,omega]
    u = [0,1/a,1/b,-2/weights[-1]]
    w = [x-dot(v,u)*z/dot(u,u) for x,z in zip(v,u)]
    assert dot(d,u) == 0
    assert dot(d,power(basis[1],2)) != 0
    vals = [dot(weights,power(v,i)) for i in [1,2,3]]
    if direct:
        mu = (a-b)**2/(a+b)
        assert mu != 0 and vals == [mu*omega**i for i in [1,2,3]]
        assert dot(weights,u) == 0 and dot(weights,power(u,2)) == 0
        assert dot(weights,power(w,2)) == mu*omega**2
        assert [x*y for x,y in zip(weights,u)] == d
        assert all(dot(d,[x*y for x,y in zip(f,v)]) == 0 for f in basis)
    else:
        B = matmul(basis,weights)
        assert rank(B) == 2
        assert all(dot(weights,[x*y for x,y in zip(f,u)]) == 0 for f in basis)
        assert all(dot(d,[x*y for x,y in zip(f,v)]) == 0 for f in basis)
        assert vals[1] == dot(weights,power(w,2)) != 0
        assert vals[0]*vals[2] == vals[1]**2
    assert v[0] == u[0] == 0 and dot(w,u) == 0
    num += 1
assert num == 30
print(f"Selected multiplication: {num} signed rational nonalgebra four-raw controls, true two-dimensional weighted quotient.")

num = 0
for m in (12,13):
    t = 13-m
    roots = list(map(F,range(1,m+1)))
    FDeg = 6-t
    for gdeg in range(3-t):
        max_degree = max(gdeg+m-3,2*FDeg)
        assert max_degree < m and 2*FDeg > m-3
        if m == 12:
            assert gdeg <= 1 and 2*FDeg <= m-2
        for deg in range(m):
            if direct:
                # Reciprocal derivative at consecutive integer roots, separately:
                from math import factorial
                value = sum(x**deg * F((-1)**(m-i-1),factorial(i)*factorial(m-i-1))
                            for i,x in enumerate(roots))
            else:
                value = F(0)
                for i,x in enumerate(roots):
                    kprime = F(1)
                    for j,y in enumerate(roots):
                        if i != j:
                            kprime *= x-y
                    value += x**deg/kprime
            assert value == int(deg == m-1)
        num += 1
assert num == 5
print("Five guarded degree cases; product and factorial leading Lagrange checks.")
