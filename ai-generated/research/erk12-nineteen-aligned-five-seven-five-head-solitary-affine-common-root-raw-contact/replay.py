#!/usr/bin/env python3
"""Exact finite tests for the fixed delayed real common-root cubic."""

from itertools import permutations
from math import prod

MOD = 479
ROOTS = (64, 163, 240, 317, 416)
D = (-1, 20, -120, 300, -330, 132)


def polynomial(roots):
    cs = [1]
    for a in roots:
        out = [0]*(len(cs)+1)
        for j, c in enumerate(cs):
            out[j] -= a*c
            out[j+1] += c
        cs = out
    return cs


def integral60(p, x, mark):
    assert all(60 % (j+mark+1) == 0 for j in range(len(p)))
    return sum(c*(60//(j+mark+1))*x**(j+mark+1) for j, c in enumerate(p))


def evclear(p, n, d):
    return sum(c*n**j*d**(3-j) for j, c in enumerate(p))


def main():
    assert 132*60 % MOD and len(set(ROOTS)) == 5
    assert all(sum(c*x**j for j,c in enumerate(D)) % MOD == 0 for x in ROOTS)
    rows = []
    for theta, xi in permutations(ROOTS, 2):
        a, b, c = [x for x in ROOTS if x not in (theta, xi)]
        s1, s2, s3 = a+b+c, a*b+a*c+b*c, a*b*c
        p = polynomial((a,b,c))
        d, n = integral60(p, xi, 1), integral60(p, xi, 2)
        assert d == 12*xi**5 - 15*s1*xi**4 + 20*s2*xi**3 - 30*s3*xi**2
        assert n == 10*xi**6 - 12*s1*xi**5 + 15*s2*xi**4 - 20*s3*xi**3
        tests = (d, n-xi*d, 8*evclear(p,n,d)+4*evclear(p,n,2*d))
        rows.append(tuple(t % MOD for t in tests))
    assert len(rows) == 20 and all(all(row) for row in rows)
    products = tuple(prod(row[j] for row in rows) % MOD for j in range(3))
    assert products == (6, 465, 449)
    print("EXACT: all 20 rational early-clock orientations, products 6, 465, 449 mod 479")


if __name__ == "__main__":
    main()
