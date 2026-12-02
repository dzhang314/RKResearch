#!/usr/bin/env python3
"""Exact denominator and excluded fixed-clock tests for the affine root."""
from math import prod


def D(x):
    return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1


def derivative(x):
    return 660*x**4-1320*x**3+900*x*x-240*x+20


for P, expected_roots, expected in (
    (479, [64, 163, 240, 317, 416], (15, 301)),
    (491, [45, 232, 246, 260, 447], (117, 307)),
):
    assert 132 % P and 2 % P
    roots = [i for i in range(P) if D(i) % P == 0]
    assert roots == expected_roots and len(set(roots)) == 5 and 0 not in roots
    tests = []
    for p in roots:
        t = p*pow(2, -1, P) % P
        a = -2*D(t)*pow(p, -1, P) % P
        b = derivative(p) % P
        denominator = (b+4*a) % P
        assert denominator and a and b
        xi = (b*t+4*a*p)*pow(denominator, -1, P) % P
        check = xi*(xi-1)*D(xi) % P
        assert check
        tests.append((p*denominator % P, check))
    assert tuple(prod(row[i] for row in tests)%P for i in range(2)) == expected
    print(f'EXACT: {P}, all five denominators and excluded clock polynomials, products {expected}')
