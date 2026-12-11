#!/usr/bin/env python3
"""Finite rank gate and exact algebra control; no RK-order inference in this replay."""
from fractions import Fraction as F
from itertools import product
from sys import argv

direct = len(argv) == 2 and argv[1] == "direct"
assert len(argv) == 1 or direct

# f5 = 4 has z = 2. The terminal selector is needed only at (3, 2, 2, True).
terminal = {
    "nonhead-off", "nonhead-grid", "active-constant", "active-self-root",
    "active-other-root", "origin-P0-nonzero", "origin-P0-zero",
    "proper-first", "proper-later",
}
patterns = {"repeated", "dormant", "fresh"}
cases = set()
for f5, k, z, live in product((3, 4), (1, 2), (1, 2), (False, True)):
    if f5 == 4 and z == 1:
        continue
    leaves = (patterns if (f5, k, live) == (4, 2, True) else
              terminal if (f5, k, z, live) == (3, 2, 2, True) else {"all"})
    cases.update((f5, k, z, live, leaf) for leaf in leaves)

if direct:
    independent = {(4, 1, 2, p, "all") for p in (False, True)}
    independent |= {(4, 2, 2, False, "all")}
    independent |= {(4, 2, 2, True, x) for x in patterns}
    independent |= {(3, k, z, False, "all") for k in (1, 2) for z in (1, 2)}
    independent |= {(3, k, z, True, "all") for k, z in [(1, 1), (1, 2), (2, 1)]}
    independent |= {(3, 2, 2, True, x) for x in terminal}
    assert independent == cases

for k in (1, 2):
    compact = [1, 3, 4, 5, 6]
    physical = [2, 4, 5, 6, 7]
    if direct:
        ranks = [19 - e for e in (18, 16, 15, 14)] + [19 - 12 - 1]
        ranks_lift = [20 - e for e in (18, 16, 15, 14)] + [20 - 12 - 1]
        assert (compact, physical) == (ranks, ranks_lift)
    for j, old, new in zip(range(4, 8), compact[1:], physical[1:]):
        n = len(range(j - 1 - k))
        assert old - k == n == new - (k + 1)
    assert 20 - (k + 1) == 19 - k

# An exact lift on a nontrivial signed clock fibre; this is not a tableau of
# any specified order. Matrices are small tuples in physical forward order.
e = lambda j, n: tuple(F(int(i == j)) for i in range(n))
dot = lambda u, v: sum((x*y for x, y in zip(u, v)), F(0))
transpose = lambda A: tuple(zip(*A))
mm = lambda A, B: tuple(tuple(dot(row, col) for col in transpose(B)) for row in A)
eta = tuple(map(F, (0, -1, 1, -2, 2, 0)))
clock = tuple(map(F, (0, 2, 2, 2, 2, 1)))
keep = (0, 1, 2, 3, 5)
n = len(keep)
P = tuple(e(j, n+1) for j in keep)
S = [e(keep.index(i), n) if i in keep else tuple(-eta[j]/eta[i] for j in keep)
     for i in range(n+1)]
B = tuple(tuple((F((i+1)*(j+2), 17) if j < i else
                 clock[keep[i]]-sum(F((i+1)*(l+2), 17) for l in range(i)) if j == i
                 else F(0)) for j in range(n)) for i in range(n))
A0 = mm(mm(S, B), P)
A = tuple(tuple(z + (eta[j]*F(3,5)/eta[i] if i == 4 else F(0))
                for j, z in enumerate(row)) for i, row in enumerate(A0))
assert all(A[i][j] == 0 for i in range(n+1) for j in range(i+1, n+1))
assert tuple(map(sum, A)) == clock
if direct:
    assert all(sum(A[i][j]*eta[i] for i in range(n+1)) == F(3,5)*eta[j]
               for j in range(n+1))
    assert all(clock[i]*S[i][j] == S[i][j]*clock[keep[j]]
               for i in range(n+1) for j in range(n))
    for v in tuple(e(j, n+1) for j in range(n+1)) + (eta,):
        bound = tuple(dot(col, v) for col in transpose(S))
        advance = tuple(dot(col, v) for col in transpose(A))
        assert tuple(dot(col, advance) for col in transpose(S)) == tuple(
            dot(col, bound) for col in transpose(B))
else:
    assert mm(P, S) == tuple(e(j, n) for j in range(n))
    assert mm((eta,), S) == ((0,)*n,)
    assert mm(A, S) == mm(S, B)
    assert mm(transpose(S), transpose(A)) == mm(transpose(B), transpose(S))
print("Lifted signed ranks and exact causal-section control: passed.")
print("Refined finite branch ledger:", len(cases))
