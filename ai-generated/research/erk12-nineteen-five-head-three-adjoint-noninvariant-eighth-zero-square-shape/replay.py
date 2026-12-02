#!/usr/bin/env python3
"""Exact primitive of each quartic quotient at all other fixed interiors."""
from itertools import permutations
from math import prod

D = [-1, 20, -120, 300, -330, 132]


def evaluate(coeffs, x, p):
    return sum(c*pow(x, i, p) for i, c in enumerate(coeffs)) % p


for p, expected_roots, expected in (
    (113, [7, 21, 57, 93, 107], 98),
    (181, [52, 81, 91, 101, 130], 141),
):
    assert D[-1] % p and 720 % p
    roots = [i for i in range(p) if evaluate(D, i, p) == 0]
    assert roots == expected_roots and len(set(roots)) == len(D)-1
    values = []
    for root, query in permutations(roots, 2):
        S = [0]*5
        S[4] = D[5] % p
        for i in (3, 2, 1, 0):
            S[i] = (D[i+1]+root*S[i+1]) % p
        assert (D[0]+root*S[0]) % p == 0
        assert [( (S[i-1] if i else 0) - root*(S[i] if i<5 else 0)) % p
                for i in range(6)] == [a%p for a in D]
        mark = sum(s*pow(query, i+2, p)*pow(i+2, -1, p)
                   for i, s in enumerate(S)) % p
        assert mark
        values.append(mark)
    assert len(values)==20 and prod(values)%p==expected
    print(f'EXACT: {p}, all 20 quotient primitives nonzero, product {expected}')
