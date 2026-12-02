"""Rational synthetic replay of the weighted-neutral tap change.

The test tableau is aligned but does not assert ordinary order twelve.
The statement tested is equality of the original and edited elementary
weights on every true rooted tree through size twelve, with actual
numerical errors at both of the first possible grades.
"""

from fractions import Fraction as Q
from functools import lru_cache


n = 19
A = [[Q(0)] * n for i in range(n)]
for i in range(1, n - 1):
    A[i][i - 1] = Q(1)
A[16][15] = Q(1, 2)
A[17][16] = Q(2)
c = [sum(row) for row in A]
c[-1] = Q(1)
y = [1 - ci for ci in c]
b = [Q(0)] * n
b[0], b[16], b[17], b[18] = map(Q, (11, 3, 2, 5))
for j in range(n - 1):
    A[-1][j] = (b[j] * y[j] - sum(b[i] * A[i][j] for i in range(n - 1))) / b[-1]
assert [sum(row) for row in A] == c


def dot(row, column):
    return sum(x * z for x, z in zip(row, column) if x and z)


def right(row, matrix):
    return tuple(dot(row, column) for column in zip(*matrix))


by = tuple(w * z for w, z in zip(b, y))
assert right(b, A) == by
r = [Q(0)] * n
r[15], r[8] = Q(1), Q(-1)
Z = [Q(0)] * n
Z[16], Z[17], Z[18] = Q(-1, 2), Q(-3, 8), Q(9, 20)
assert dot(b, Z) == dot(by, Z) == dot(r, Z) == 0
Anew = [[A[i][j] + Z[i] * r[j] for j in range(n)] for i in range(n)]
assert [sum(row) for row in Anew] == c
assert A[16][15] != 0 and Anew[16][15] == 0
assert right(b, Anew) == by and right(by, Anew) == right(by, A)
assert all(Anew[i][j] == 0 for i in range(n) for j in range(i, n))

# The children of each unlabelled tree are a nondecreasing tuple of
# earlier IDs. This is the actual rooted recursion, not a word scan.
trees = [()]
sizes = [1]
by_size = [[0]]
for size in range(2, 13):
    @lru_cache(None)
    def forests(remaining, least):
        if remaining == 0:
            return ((),)
        return tuple(
            (j,) + suffix
            for j in range(least, len(trees))
            if sizes[j] <= remaining
            for suffix in forests(remaining - sizes[j], j)
        )

    roots = forests(size - 1, 0)
    by_size.append(list(range(len(trees), len(trees) + len(roots))))
    trees.extend(roots)
    sizes.extend([size] * len(roots))

assert [len(indices) for indices in by_size] == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766]


def profiles(matrix):
    sparse = [tuple((j, a) for j, a in enumerate(row) if a) for row in matrix]
    answer, advances = [], []
    for children in trees:
        x = [Q(1)] * n
        for child in children:
            x = [z * a for z, a in zip(x, advances[child])]
        answer.append(tuple(x))
        advances.append(tuple(sum(a * x[j] for j, a in row) for row in sparse))
    return answer


old, new = profiles(A), profiles(Anew)
assert all(dot(r, x) == 0 for x, size in zip(old, sizes) if size <= 9)
assert any(dot(r, x) != 0 for x, size in zip(old, sizes) if size == 10)
changes = [0] * 12
for x, xnew, size in zip(old, new, sizes):
    assert dot(b, x) == dot(b, xnew)
    changes[size - 1] += x != xnew
assert changes[:10] == [0] * 10 and all(changes[10:])
print("7813 rooted weights unchanged; changed numerical profiles by size:", changes)
