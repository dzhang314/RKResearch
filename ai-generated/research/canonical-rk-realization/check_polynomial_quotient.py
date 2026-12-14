#!/usr/bin/env python3
"""Exact restricted stage spaces. Python standard library only."""
from fractions import Fraction as F
from math import comb, factorial


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def mul(x, y):
    return tuple(a*b for a, b in zip(x, y))


def act(A, x):
    return tuple(dot(row, x) for row in A)


def basis(cols):
    pivots = {}
    for col in cols:
        v = tuple(map(F, col))
        for i, u in pivots.items():
            if v[i]:
                v = tuple(x-v[i]*y for x, y in zip(v, u))
        i = next((i for i, x in enumerate(v) if x), None)
        if i is not None:
            pivots[i] = tuple(x/v[i] for x in v)
    return list(pivots.values())


def restricted(A, d):
    one = (F(1),)*len(A)
    c = act(A, one)
    W = [one]
    while True:
        # One closure round: C, and all products of 1 to d images.
        new = W + [mul(c, x) for x in W]
        images = basis(act(A, x) for x in W)
        layer = [one]
        for _ in range(d):
            layer = basis(mul(x, y) for x in layer for y in images)
            new.extend(layer)
        V = basis(new)
        if len(V) == len(W):
            return V
        W = V


def compare(A, b, B, w, d):
    J = [x+(0,)*len(B) for x in A] + [(0,)*len(A)+y for y in B]
    diff = tuple(b)+tuple(-z for z in w)
    return all(not dot(diff, x) for x in restricted(J, d))


def sharp(d):
    n = d+3
    L = (0,)+tuple((-1)**(d+1-i)*comb(d+1, i) for i in range(d+2))
    for mode in (1, 2, 3):
        A = [[0]*n for _ in range(n)]
        if mode == 3:
            A[0][0] = 2
        for i in range(d+2):
            row = A[i+1]
            if mode == 3:
                row[:3] = [i, 1-2*i, i]
            else:
                row[:2] = [1-i, i]
        if mode != 1:
            A[-1] = [x+y for x, y in zip(A[-1], L)]
        A = list(map(tuple, A))
        assert all(not any(row[i+(mode != 1):]) for i, row in enumerate(A))
        assert len(basis(A)) == mode+1
        W = restricted(A, d)
        assert len(W) == n-1 and all(not dot(L, x) for x in W)
        assert len(restricted(A, d+1)) == n
        one = (1,)*n
        AW = basis(act(A, x) for x in W)
        assert (len(basis(AW+[one])) == len(AW)) == (mode == 3)
        ac = act(A, act(A, one))
        assert dot(L, [z**(d+1) for z in ac]) == factorial(d+1)
        if mode == 1:
            parts = []
            for sign in (1, -1):
                idx = [0, 1]+[i for i in range(2, n) if sign*L[i] > 0]
                B = [tuple(A[i][j] for j in idx) for i in idx]
                w = [max(sign*L[i], 0)+(i <= 1) for i in idx]
                assert len(basis(B)) == 2 and sum(w) == 2**d+2
                parts.extend([B, [F(v, sum(w)) for v in w]])
            assert compare(*parts, d) and not compare(*parts, d+1)


def seven():
    A = [(0,)*7] + [(i,)+(0,)*6 for i in range(1, 4)]
    A += [(-i, 3*i, -3*i, i, 0, 0, 0) for i in range(1, 4)]
    b = [F(1, 7)]*7
    c = act(A, (1,)*7)
    X = tuple(F(x, 6) for x in act(A, [v**3 for v in c]))
    assert X == (0, 0, 0, 0, 1, 2, 3)
    W = restricted(A, 2)
    assert len(W) == 6 and len(set(zip(*W))) == 7
    assert all(z[6] == z[0]-3*z[4]+3*z[5] for z in W)
    B = [row[:6] for row in A[:6]]
    w = [F(i, 7) for i in (2, 1, 1, 1, -2, 4)]
    assert compare(A, b, B, w, 2)
    D = [row[:5] for row in A[:4]]+[tuple(F(7*x, 3) for x in A[4][:5])]
    u = [F(i, 49) for i in (10, 7, 7, 7, 18)]
    assert compare(A, b, D, u, 2) and not compare(A, b, D, u, 3)
    for T, v in ((A, b), (D, u)):
        clocks = act(T, (1,)*len(T))
        vals = [F(x, 6) for x in act(T, [a**3 for a in clocks])]
        m = [sum(w*x**j for w, x, a in zip(v, vals, clocks) if not a)
             for j in range(3)]
        assert m == [F(4, 7), F(6, 7), F(14, 7)]
        assert m[0]*m[2]-m[1]**2 == F(20, 49)
    assert len(restricted(A, 0)) == 4


if __name__ == '__main__':
    for degree in range(1, 7):
        sharp(degree)
    print('d = 1,...,6: all three rank thresholds and split ERK pairs verified.')
    seven()
    print('7 distinct profiles, dimension 6; quadratic minimum 5, determinant 20/49.')
