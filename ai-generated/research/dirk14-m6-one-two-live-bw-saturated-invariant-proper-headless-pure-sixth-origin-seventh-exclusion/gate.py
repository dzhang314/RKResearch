#!/usr/bin/env python3
"""Exact fixed sextic and next-event arithmetic; independent direct route."""
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial, prod
from sys import argv

D = [1, -27, 225, -825, 1485, -1287, 429]
direct = len(argv) == 2 and argv[1] == "direct"
assert len(argv) == 1 or direct


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def add(a, b):
    c = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        c[i] += x
    for i, x in enumerate(b):
        c[i] += x
    return trim(c)


def scale(a, x):
    return trim([x * t for t in a])


def mul(a, b):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c)


def gcd(a, b):
    a, b = list(map(F, a)), list(map(F, b))
    while b:
        while len(a) >= len(b):
            a = add(a, [0] * (len(a)-len(b)) + scale(b, -a[-1]/b[-1]))
        a, b = b, a
    return scale(a, 1/a[-1])


def bareiss(mat):
    a = [r[:] for r in mat]
    s, den = 1, 1
    for k in range(len(a)-1):
        h = next((h for h in range(k, len(a)) if a[h][k]), None)
        if h is None:
            return 0
        if h != k:
            a[h], a[k] = a[k], a[h]
            s = -s
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                q, r = divmod(a[i][j]*a[k][k]-a[i][k]*a[k][j], den)
                assert r == 0
                a[i][j] = q
            a[i][k] = 0
        den = a[k][k]
    return s*a[-1][-1]


def sylvester(a, b):
    d, e = len(a)-1, len(b)-1
    return bareiss(
        [[0]*i + a + [0]*(e-1-i) for i in range(e)] +
        [[0]*i + b + [0]*(d-1-i) for i in range(d)]
    )


def mu(m, j):
    if direct:
        return sum(F((-1)**i*comb(m-1, i), j+i+1) for i in range(m))
    return F(factorial(j)*factorial(m-1), factorial(j+m))


def determinant(m):
    if not direct:
        A = [[(-1)**(3-r)*comb(3,r)*prod(2+i+r+s for s in range(1,m+2))
              for r in range(4)] for i in (0,1)]
        B = [[v*(2+i+r) for r,v in enumerate(a)] for i,a in enumerate(A)]
        return add(mul(A[0], B[1]), scale(mul(A[1], B[0]), -1))
    # Undivided 5x5 row determinant at X=2..6, with only
    # the common ζ^2 scalar factored from each non-polynomial column.
    rows = []
    for k in range(5):
        x = 2+k
        l = factorial(x+m+1)//factorial(x)
        rows.append([[1],[x],[x*x],[0]*k+[l],[0]*k+[x*l]])
    det = []
    for perm in permutations(range(5)):
        parity = sum(perm[i] > perm[j] for i in range(5) for j in range(i+1,5))
        term = [(-1)**parity]
        for i,j in enumerate(perm):
            term = mul(term, rows[i][j])
        det = add(det, term)
    assert not det[0] and all(v % 2 == 0 for v in det)
    return [v//2 for v in det[1:]]


for m in range(2,7):
    assert all(mu(m,j) == F(j,j+m)*mu(m,j-1) != 0 for j in range(2,9))
    assert sum(a*mu(m,i+2) for i,a in enumerate(D)) == 0
    minor = determinant(m)
    assert len(minor) == 7
    if direct:
        assert sylvester(D,minor) != 0
    else:
        assert gcd(D,minor) == [1]
    print(f"m={m}: through-eight normalized moments and degree-six proper-event determinant verified")


# Exact shift-factor identity, checking a determining coefficient set:
# affine in A,B,C and quadratic in (tau,delta). Degree in X is bounded
# directly from the products, including either choice of diagonal.
for m, (A,B,C), (tau,delta) in product(
        range(2,7), [(0,0,0),(1,0,0),(0,1,0),(0,0,1)],
        [(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1)]):
    if not direct:
        X, X2, g, h = [0,1], [0,0,1], [m,1], [m+1,1]
        U = add(add(mul([-1,A],mul(g,h)),scale(mul(X2,h),B)),
                scale(mul(X2,[1,1]),C))
        Q = mul([tau,-delta],mul(g,h))
        Up = [sum(U[n]*comb(n,j) for n in range(j,len(U))) for j in range(len(U))]
        Qp = [sum(Q[n]*comb(n,j) for n in range(j,len(Q))) for j in range(len(Q))]
        right = add(scale(U,tau),Q)
        shift = add(mul(mul(X,[tau,-delta]),Up),
                    scale(mul(mul([m+2,1],[tau-delta,-delta]),right),-1))
        raw = add(mul(mul(Q,X),Up),scale(mul(mul(g,Qp),right),-1))
        assert len(shift) <= 6 and (not shift or shift[0]==0)
        assert raw == mul(mul(g,h),shift)
    else:
        def u(x):
            return (A*x-1)*(x+m)*(x+m+1)+B*x*x*(x+m+1)+C*x*x*(x+1)
        def q(x):
            return (tau-delta*x)*(x+m)*(x+m+1)
        def pair(x):
            return x*(tau-delta*x)*u(x+1)-(x+m+2)*(tau-delta*(x+1))*(tau*u(x)+q(x))
        values = [pair(x) for x in range(9)]
        assert values[0] == 0
        for k in range(6):
            values = [y-x for x,y in zip(values, values[1:])]
        assert values == [0,0,0]
        for x in range(-4,5):
            assert pair(x)*(x+m)*(x+m+1) == (
                x*q(x)*u(x+1) - (x+m)*q(x+1)*(tau*u(x)+q(x)))
print("Fresh weighted: exact shifted factor, degree <= 5 and automatic zero at X=0.")

for m in range(2,7):
    # The value at zero of each independent contribution to the
    # cleared polynomial, hence uniformly in all four moving constants.
    if direct:
        den_factor_roots = [(1,-m,-m-1),(0,1,-m,-m-1),
                            (0,0,1,-m-1),(0,0,1,-1),(0,-m,-m-1,1-m)]
        values = [prod(-r for r in roots) for roots in den_factor_roots]
    else:
        xm,xp,xa = [-1,1],[m,1],[m+1,1]
        cols = [mul(xm,mul(xp,xa)),mul([0,1],mul(xm,mul(xp,xa))),
                mul([0,0,1],mul(xm,xa)),mul([0,0,1],mul(xm,[1,1])),
                mul([0,1],mul([m-1,1],mul(xp,xa)))]
        assert all(len(a)<=5 for a in cols)
        values=[a[0] for a in cols]
    assert values == [-m*(m+1),0,0,0,0]
print("Charged zero: exact padded quartic has the uniform nonzero constant.")
