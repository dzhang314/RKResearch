#!/usr/bin/env python3
"""Independent exact reflected cubic gate."""
from itertools import combinations
from math import prod

D = (-1, 20, -120, 300, -330, 132)
P = 479
ROOTS = (64, 163, 240, 317, 416)


def eval_poly(a, x):
    return sum(v*x**j for j, v in enumerate(a))


def ref_poly(roots):
    a = [1]
    for root in roots:
        b = [0] * (len(a) + 1)
        for j, v in enumerate(a):
            b[j] += (1-root)*v
            b[j+1] -= v
        a = b
    return a


def main():
    points = range(6)
    assert all(eval_poly(D, 1-x) == -eval_poly(D, x) for x in points)
    assert len(set(ROOTS)) == 5 and not {0, 1}.intersection(ROOTS)
    assert D[-1] % P and all(eval_poly(D, x) % P == 0 for x in ROOTS)
    gates = [sum(v*(60//(j+2))*x**(j+2) for j,v in enumerate(ref_poly(Z))) % P
             for Z in combinations(ROOTS, 3) for x in (*ROOTS, 1)
             if all((x+z-1) % P != 0 for z in Z)]
    assert len(gates) == 30 and 0 not in gates and prod(gates) % P == 158
    print("EXACT: Jacobi reflection and 30 reflected cubic gates, product 158 modulo 479")


if __name__ == "__main__":
    main()
