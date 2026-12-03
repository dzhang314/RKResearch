#!/usr/bin/env python3
"""Exclude the reflected fixed-clock ratio 3/2 at three split primes."""
from itertools import permutations

D = [-1, 20, -120, 300, -330, 132]
for p,expected in ((479,332),(653,192),(1373,137)):
    def val(x):
        return sum(c*pow(x,i,p) for i,c in enumerate(D)) % p
    roots = [j for j in range(p) if val(j)==0]
    assert len(roots)==5 and 0 not in roots and 1 not in roots
    assert all((1-j)%p in roots for j in roots) and 132%p
    prod = 1
    for y,x in permutations(roots,2):
        prod = prod*(2*y-3*x)%p
    assert prod==expected
    print(f"Exact split {p}: all 20 oriented fixed ratios excluded, product {prod}.")
