#!/usr/bin/env python3
"""Exact Cramer and chronological primitive gates for the common quadratic."""
from itertools import combinations
from math import prod

P = 181
ROOTS = [52, 81, 91, 101, 130]
SITES = [*ROOTS, 1]
D = [-1, 20, -120, 300, -330, 132]


def moment(z, x, j):
    return (60 // (j+2))*x**(j+2)-z*(60 // (j+1))*x**(j+1)


def common_value(z, x, k):
    a, b, c, d = (moment(z, x, j) for j in range(1, 5))
    return ((a*c-b*b)*k*k+(b*c-a*d)*k+(b*d-c*c)) % P


def det3(mat):
    (a, b, c), (d, e, f), (g, h, i) = mat
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def pivot(z, x, y):
    rows = [(moment(z, x, j), moment(z, y, j), x**j) for j in range(1, 5)]
    minors = (det3(m) % P for m in combinations(rows, 3))
    return next((a for a in minors if a), 0)


def main():
    assert len(set(ROOTS)) == 5 and not {0, 1}.intersection(ROOTS)
    assert D[-1] % P and all(sum(v*x**j for j, v in enumerate(D)) % P == 0 for x in ROOTS)
    values = [common_value(z, x, k) for z in ROOTS for x in SITES if x != z for k in [0, *SITES]]
    pivots = [pivot(z, x, y) for z in ROOTS for x in SITES if x != z
              for y in SITES if y not in [z, x]]
    for gates, n, val in [(values, 175, 131), (pivots, 100, 136)]:
        assert len(gates) == n and 0 not in gates and prod(gates) % P == val
        print(f"EXACT: {n} gates, product {val} modulo {P}")


if __name__ == "__main__":
    main()
