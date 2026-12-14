#!/usr/bin/env python3
"""Finite quadratic horizon: literal tree replay over Q and Z/12."""
from fractions import Fraction as F
from math import gcd, prod
from minimal_check import output, tree_data


def shift(n):
    return [{}]+[{i-1: 1} for i in range(1, n)]


def replay_sharpness():
    for n in range(2, 7):
        trees, sizes, _ = tree_data(2*n-1)
        A = shift(n)
        B = shift(n)
        theta = F(1, 3)
        B[-1] = {n-2: 1-theta}
        if n > 2:
            B[-1][n-3] = theta
        u = [F(1, n)]*n
        w = u[:]
        w[-2] += theta*u[-1]
        w[-1] -= theta*u[-1]
        left = output(A, w, trees)
        right = output(B, u, trees)
        diffs = [(k, a-b) for k, a, b in zip(sizes, left, right) if a != b]
        assert diffs == [(2*n-1, u[-1]*theta*(1-theta))]
    for m in range(2, 10):
        n = max(1, m//2)
        trees, sizes, _ = tree_data(m)
        b = [1]+[0]*(m-1)
        b[-1] += 1
        b[-2] -= 1
        left = output(shift(m), b, trees)
        right = output(shift(n), [1]+[0]*(n-1), trees)
        diffs = [(k, a-b) for k, a, b in zip(sizes, left, right) if a != b]
        assert diffs == [(m, 1)]


def cardinality(cols, N):
    """Size of a generated submodule, splitting off one coordinate at a time."""
    count = 1
    while cols and cols[0]:
        D = N
        pivot = (0,)*len(cols[0])
        for v in cols:
            d = gcd(D, v[0])
            if d < D:
                a, b = next((a, b) for a in range(N) for b in range(N)
                            if (a*D+b*v[0]) % N == d)
                pivot = tuple((a*x+b*y) % N for x, y in zip(pivot, v))
                D = d
        count *= N//D
        # Include torsion multiples of the pivot in the kernel.
        cols = list({tuple((x-(v[0]//D)*y) % N
                           for x, y in zip(v[1:], pivot[1:])) for v in cols}
                    | {tuple((N//D)*y % N for y in pivot[1:])})
    return count


def profiles(A, trees, N):
    av = []
    for ch in trees:
        v = tuple(prod(av[j][i] for j in ch) % N for i in range(len(A)))
        av.append(tuple(sum(a*v[j] for j, a in row.items()) % N for row in A))
        yield v


def replay_composite():
    N, m, n = 12, 6, 5
    A = shift(m)
    B = shift(n)
    B[1][0] = 7
    B[2][1] = 5
    B[3][0] = 1
    assert all(gcd(T[i][i-1], N) == 1 for T in (A, B) for i in range(1, len(T)))
    ideals = []
    D = N
    for i in range(n):
        D = gcd(D, *(B[i].get(j, 0)-A[i].get(j, 0) for j in range(n)))
        ideals.append(D)
    assert ideals == [12, 6, 2, 1, 1]
    trees, _, _ = tree_data(max(m, 2*n-1))
    allowed, cols = [], []
    for ch, v, w in zip(trees, profiles(A, trees, N), profiles(B, trees, N)):
        assert all((v[i]-w[i]) % ideals[i] == 0 for i in range(n))
        allowed.append(sum(bool(trees[j]) for j in ch) <= 2 and
                       all(allowed[j] for j in ch))
        if allowed[-1]:
            cols.append(v+w)
    assert cardinality(cols, N) == N**m*prod(N//d for d in ideals)
    # Identical b on the common prefix, with only the first two differences
    # hidden by nonzero annihilators. The next output detects a violation.
    good = (5, 2, 6, 0, 0)
    bad = (6, 1, 6, 0, 0)
    for b, expected in [(good, True), (bad, False)]:
        assert sum(b) % N == 1
        assert all(sum(b[i]*(col[i]-col[m+i]) for i in range(n)) % N == 0
                   for col in cols) == expected


if __name__ == '__main__':
    replay_sharpness()
    print('Literal trees over Q: sharp 2n-1 for n = 2,...,6; sharp m for m = 2,...,9.')
    replay_composite()
    print('Z/12: joint quadratic span size and torsion readouts verified (widths 6,5).')
