"""Exact polynomial check of both early-unit full reads and their determinant."""

from fractions import Fraction as F
from math import comb


def add(*polys):
    out = {}
    for p in polys:
        for k, a in p.items():
            out[k] = out.get(k, 0) + a
    return {k: a for k, a in out.items() if a}


def mul(p, q):
    return add(*({i + j: a * b} for i, a in p.items() for j, b in q.items()))


def scale(p, a):
    return {k: a * b for k, b in p.items() if a * b}


def power(p, n):
    out = {0: 1}
    for _ in range(n):
        out = mul(out, p)
    return out


L = ((-1, 12, -30, 20), (1, -20, 90, -140, 70))
for p in L:
    for j in range(3):
        assert sum(F(x, i + j + 1) for i, x in enumerate(p)) == 0


def full(p, j):
    return add(
        *(
            {
                len(p) - 1 - i: x
                * sum(F((-1) ** k * comb(j, k), i + k + 1) for k in range(j + 1))
            }
            for i, x in enumerate(p)
        )
    )


w = {0: -1, 1: 1}
m11, m12 = (full(p, 1) for p in L)
m21, m22 = (full(p, 2) for p in L)
assert m11 == scale(mul(power(w, 2), {0: -2, 1: 1}), F(-1, 2))
assert m12 == scale(mul(power(w, 2), {0: 14, 1: -14, 2: 3}), F(1, 6))
assert m21 == scale(power(w, 3), F(-1, 3))
assert m22 == scale(mul(power(w, 3), {0: -2, 1: 1}), F(1, 3))
assert add(mul(m11, m22), scale(mul(m12, m21), -1)) == scale(power(w, 6), F(-1, 9))
print("early-unit rank determinant = -(v-1)^6/9")
