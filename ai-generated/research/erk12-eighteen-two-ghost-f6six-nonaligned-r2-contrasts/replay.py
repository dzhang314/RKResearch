#!/usr/bin/env python3
"""Paid fixed moments and degree-preserving adjacent Jacobi coprimeness."""
from fractions import Fraction as Q

D4 = [1, -14, 56, -84, 42]
D5 = [-1, 20, -120, 300, -330, 132]
p = 181
roots = [52, 81, 91, 101, 130]

def eval_mod(f, x):
    return sum(a * pow(x, i, p) for i, a in enumerate(f)) % p

def beta12(f, mark):
    return sum(Q(a, i+mark+2)-Q(a, i+mark+3) for i, a in enumerate(f))

assert all(beta12(D4, j) == 0 for j in range(4))
assert all(beta12(D5, j) == 0 for j in range(5))
assert sum(Q(a, i+2) for i, a in enumerate(D5)) == Q(1, 42)
assert sum(Q(a, i+2)-Q(a, i+1) for i, a in enumerate(D5)) == Q(1, 42)
assert all(p % j for j in range(2, 14))
assert D4[-1] % p and D5[-1] % p and len(set(roots)) == 5
D5p = [i*a for i, a in enumerate(D5) if i]
assert all(x not in (0,1) and eval_mod(D5, x) == 0 and eval_mod(D5p, x)
           for x in roots)
assert [eval_mod(D4, x) for x in roots] == [21, 172, 68, 172, 21]
print("PASS: fixed weighted Jacobi moments, two 1/42 endpoint masses, and five split coprime residues")
