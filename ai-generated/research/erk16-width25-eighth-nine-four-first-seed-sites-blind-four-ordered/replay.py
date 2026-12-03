"""Exact normalized 3+2 unweighted reverse-stop calculation."""

from fractions import Fraction as F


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


def primitive(p):
    return {k + 1: F(a, k + 1) for k, a in p.items()}


L = (dict(enumerate((-1, 12, -30, 20))), dict(enumerate((1, -20, 90, -140, 70))))
for p in L:
    for j in range(3):
        assert sum(primitive(mul({j: 1}, p)).values()) == 0
w = {0: -1, 1: 1}
m11, m12 = (primitive(mul(w, p)) for p in L)
m21, m22 = (primitive(mul({1: 1}, mul(w, p))) for p in L)
assert m11 == scale(mul({1: 1}, mul(power(w, 2), {0: 2, 1: -9, 2: 8})), F(1, 2))
assert m12 == scale(mul({1: 1}, mul(power(w, 2), {0: -6, 1: 51, 2: -112, 3: 70})), F(1, 6))
assert m21 == scale(mul({2: 1}, mul(power(w, 2), {0: 3, 1: -20, 2: 20})), F(1, 6))
assert m22 == scale(mul({2: 1}, mul(power(w, 2), mul({0: -1, 1: 2}, {0: 1, 1: -10, 2: 10}))), F(1, 2))
D = {0: 6, 1: -15, 2: 10}
assert add(mul(m11, m22), scale(mul(m12, m21), -1)) == scale(mul({4: 1}, mul(power(w, 6), D)), F(1, 9))
assert scale(D, 40) == add(power({0: -15, 1: 20}, 2), {0: 15})
print("unweighted stop determinant and positive quadratic exact")
