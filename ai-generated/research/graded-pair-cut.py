"""Exact order-four check for the matched pure pivot in PROOF-CORE.md."""
from fractions import Fraction as Q


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def matvec(a, x):
    return tuple(dot(row, x) for row in a)


def mul(x, y):
    return tuple(a * b for a, b in zip(x, y, strict=True))


def profiles(a):
    one = (1,) * len(a)
    c = matvec(a, one)
    c2 = mul(c, c)
    ac = matvec(a, c)
    return (one, c, ac, c2, matvec(a, ac), matvec(a, c2), mul(c, ac), mul(c2, c))


a = tuple(tuple(Q(u, 3) for u in row) for row in (
    (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (-1, 3, 0, 0, 0),
    (2, -3, 3, 0, 0), (0, 3, 3, -3, 0),
))
b = tuple(Q(i, 8) for i in (1, 3, 2, 1, 1))
exact = (1, Q(1, 2), Q(1, 6), Q(1, 3), Q(1, 24), Q(1, 12), Q(1, 8), Q(1, 4))
trees = profiles(a)
assert all(b) and tuple(dot(b, t) for t in trees) == exact
assert all(t[2] == t[3] for t in trees[:4]) and trees[5][2] != trees[5][3]
_, c, ac, c2, _, ac2, _, c3 = trees
v = tuple(Q(3, 2) * ((x - 1) * (y - z / 2) + 3 * (f - g / 3))
          for x, y, z, f, g in zip(c, ac, c2, ac2, c3, strict=True))
assert v == (0, 0, 0, 1, -1)

rows = (0, 1, 2, 4)
copy = (0, 1, 2, 2, 3)
av = matvec(a, v)
assert tuple(av[i] - v[i] * (av[3] - av[2]) for i in rows) == (0, 0, 0, -1)
b4 = tuple(sum(b[i] for i, owner in enumerate(copy) if owner == j) for j in range(4))
a4, raw = (
    tuple(tuple(sum(a[i][k] - factor * v[i] * (a[3][k] - a[2][k])
                    for k, owner in enumerate(copy) if owner == j)
                for j in range(4)) for i in rows)
    for factor in (1, 0)
)
assert a4 == (a[0][:4], a[1][:4], a[2][:4], (1, -1, 1, 0))
assert b4 == (Q(1, 8), Q(3, 8), Q(3, 8), Q(1, 8))
assert tuple(dot(b4, t) for t in profiles(a4)) == exact
assert dot(b4, profiles(raw)[5]) == Q(1, 18)
print("Eight order-four conditions verified for the original and the corrected 3/8 rule.")
print("Naive deletion gives 1/18 instead of 1/12; the advance defect has rank one.")
