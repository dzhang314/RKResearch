"""Exact anchored size-three Gram determinant used in the section 1 cut."""
from fractions import Fraction as Q
from itertools import permutations

H = [[Q(1, i+j+2) for j in range(3)] for i in range(3)]
det = Q(0)
for p in permutations(range(3)):
    v = Q((-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3)))
    for i in range(3):
        v *= H[i][p[i]]
    det += v
assert det == Q(1, 43200)
print("exact anchored size-three Gram determinant:", det)

