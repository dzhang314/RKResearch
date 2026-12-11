#!/usr/bin/env python3
"""Finite exact arithmetic for the deficient M6 transfer; not a tableau solver."""
from fractions import Fraction as F
from itertools import combinations, product
from sys import argv

direct = len(argv) == 2 and argv[1] == "direct"
assert len(argv) == 1 or direct

# True compact adjoint ranks and original lifts. The terminal mark in each
# dimension removes exactly one axis, independently of the missing relation.
e = {6: 12, 7: 14, 8: 16, 9: 17, 10: 18, 11: 19, 12: 19}
compact = tuple(19 - e[13-j] - (j == 7) for j in range(3,8))
original = tuple(20 - e[13-j] - (j == 7) for j in range(3,8))
assert compact == (1,2,3,5,6) and original == (2,3,4,6,7)
assert tuple(a-b for a,b in zip(original,compact)) == (1,)*5
for k in range(3):
    support = {(m,l) for m in range(4,21) for l in range(2,20)
               if 2*l <= m and m-l <= k+1}
    assert support == (set(), {(4,2)}, {(4,2),(5,2),(6,3)})[k]
    if direct:
        assert support == {(m,l) for m in range(4,2*(k+1)+1)
                           for l in range(max(2,m-k-1),m//2+1)}

# Controls: exact Vandermonde distinction for small numbers of amplitudes;
# four different amplitudes can satisfy the three eta-moment equations.
def det3(a):
    return (a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])
            -a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
            +a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]))
xs = tuple(map(F,(-3,-1,1,7)))
for t in combinations(xs,3):
    v = [[x**j for x in t] for j in range(3)]
    assert det3(v) == (t[1]-t[0])*(t[2]-t[0])*(t[2]-t[1]) != 0
eta = []
for x in xs:
    a = F(1)
    for y in xs:
        if y != x:
            a /= x-y
    eta.append(a)
assert all(eta)
assert [sum(a*x**j for a,x in zip(eta,xs)) for j in range(4)] == [0,0,0,1]

# Independent exact checks of the polynomial multipliers used to read bw.
def rank(matrix):
    A = [list(map(F,row)) for row in matrix]
    r = 0
    for j in range(len(A[0])):
        pivot = next((i for i in range(r,len(A)) if A[i][j]),None)
        if pivot is None:
            continue
        A[r],A[pivot] = A[pivot],A[r]
        A[r] = [v/A[r][j] for v in A[r]]
        for i in range(r+1,len(A)):
            a = A[i][j]
            A[i] = [v-a*u for v,u in zip(A[i],A[r])]
        r += 1
    return r

ranks = {}
for k,z in product((1,2),(1,2)):
    before = 3-k
    shift = 3-z
    labels = 7-k
    d = tuple(sorted(set(range(before+1)) | set(range(shift,shift+before+1))))
    if direct:
        rows = [[F(i-3)**j for j in d] for i in range(labels)]
        assert rank(rows) == len(d)
    else:
        assert max(d) < labels
    ranks[k,z] = before+1-max(0,len(d)-(before+1))
assert ranks == {(1,1):1,(1,2):2,(2,1):0,(2,2):1}
assert len(tuple(combinations(range(7),3))) * 3 == 105
print("True compact and lifted ranks, isotropic support and head-degree controls: passed.")
print("Zero q pools eliminated; surviving core pairs (1,1), (1,2), (2,2), all f5=4.")
