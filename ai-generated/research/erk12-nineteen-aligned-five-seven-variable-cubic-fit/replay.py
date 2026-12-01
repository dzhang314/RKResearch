#!/usr/bin/env python3
"""Exact finite checks for the variable cubic fit; no floating arithmetic."""
from itertools import combinations
from math import prod

D = [-1, 20, -120, 300, -330, 132]
ROOTS = {181: (52, 81, 91, 101, 130), 479: (64, 163, 240, 317, 416)}


def poly(roots):
    a = [1]
    for r in roots:
        b = [0] * (len(a) + 1)
        for j, v in enumerate(a):
            b[j] -= r * v
            b[j + 1] += v
        a = b
    return a


def check_roots(p):
    roots = ROOTS[p]
    assert len(set(roots)) == 5 and not {0, 1}.intersection(roots)
    assert 132 % p and all(sum(a * x**k for k, a in enumerate(D)) % p == 0 for x in roots)


def moment(Z, x, m):
    return sum(a * (60 // (j + m + 1)) * x**(j + m + 1) for j, a in enumerate(poly(Z)))


def determinant2(Z, x):
    a, b, c = (moment(Z, x, i) for i in range(1, 4))
    return a*c-b*b


def determinant3(Z, x):
    a, b, c, d, e = (moment(Z, x, i) for i in range(1, 6))
    return a*(c*e-d*d)-b*(b*e-c*d)+c*(b*d-c*c)


def hankel(p, m):
    roots = ROOTS[p]
    det = determinant2 if m == 1 else determinant3
    return [det(Z, x) % p for x in (*roots, 1) for k in range(5 - 2*m)
            for Z in combinations((0, *roots), k) if x not in Z]


def linear_at_fixed(p):
    roots = ROOTS[p]
    return [(moment(Z, x, 2)-eta*moment(Z, x, 1)) % p for Z in combinations(roots, 3)
            for x in (*roots, 1) if x not in Z for eta in (0, *roots, 1) if eta != x]


def two_receivers(p):
    roots = ROOTS[p]
    return [(moment(Z, x, 1)*moment(Z, y, 2)-moment(Z, x, 2)*moment(Z, y, 1)) % p
            for Z in combinations(roots, 3) for x in (*roots, 1) if x not in Z
            for y in (*roots, 1) if y != x]


def main():
    for p in ROOTS:
        check_roots(p)
    for values, n, value, p in [
        (hankel(181, 1), 102, 96, 181), (hankel(181, 2), 6, 59, 181),
        (linear_at_fixed(479), 180, 172, 479), (two_receivers(479), 150, 309, 479),
    ]:
        assert len(values) == n and 0 not in values and prod(values) % p == value
        print(f"EXACT: {n} gates, product {value} modulo {p}")


if __name__ == "__main__":
    main()
