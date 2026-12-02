"""Exact symbolic defects and complete fixed-pair guards."""

from itertools import permutations
from math import isqrt, prod

import sympy as s


a, w, v, z = s.symbols("a w v z")
one = s.Integer(1)


def p(x, b):
    return x * (x - b)


def jp(x, b):
    return x**2 * (x / 3 - b / 2)


def jb(x):
    return x**2 * (x**2 / 4 - (1 + w) * x / 3 + w / 2)


r = jb(one) * (w - v) / (jb(w) * (1 - v))
n21 = (-jp(one, a) + r * jp(w, a)) / p(one, a)
n32 = (-jp(one, one) * (w - v) - r * jp(w, one) * (v - 1)) / (
    (w - 1) * r * p(w, one))
e3 = (-jp(one, a) + (p(one, a) - r * p(w, a)) * n32
      - p(one, a) * n21 * (v - 1) / (w - 1))
d0 = w**2 - 4*w + 1
assert s.cancel(s.factor(e3) - (a - 1)*(d0*v + w**2 + w)/(2*(w - 2)*(2*w - 1))) == 0
V = -(w**2 + w) / d0
assert s.cancel(r.subs(v, V) + 1/w**2) == 0
sigma = (w + 1 - 3*a)/(3*(a - 1)*(w - 1))
tau = d0/(2*(w - 2)*(2*w - 1))
assert s.cancel(n21.subs(v, V)/(w - 1) - sigma) == 0
assert s.cancel(n32.subs(v, V)*(w - 1)/((V - 1)*(V - w)) - tau) == 0

r = -1/w**2
L_b = -jb(one)*(z - V)/(1 - V)
L_q = (-jp(one, one)*(w - z) - r*jp(w, one)*(z - 1))/(w - 1)
rz = -L_b / jb(z)
n42 = (rz*jp(z, one) + L_q)/(r*p(w, one))
n41 = (rz*jp(z, a) - jp(one, a) - r*p(w, a)*n42)/p(one, a)
n43 = sigma*(z - 1) - n41 - n42
e4 = (w - 1)*n42 + (V - 1)*n43 - tau*(z - 1)*(z - w)
target = -3*(z - w)*(z - 1)*(d0*z + w**2 + w)**2 / (
    2*(w - 2)*(2*w - 1)*d0*(3*z**2 - 4*(w + 1)*z + 6*w))
assert s.cancel(s.factor(e4) - target) == 0
print("EXACT: the third and fourth rational identity defects and calibrated ratios")


def d(x):
    return ((((132*x - 330)*x + 300)*x - 120)*x + 20)*x - 1


def check(q, expected):
    assert 132 % q and all(q % n for n in range(2, isqrt(q) + 1))
    roots = [x for x in range(q) if d(x) % q == 0]
    assert len(roots) == 5 and not {0, 1}.intersection(roots)
    assert all(d(1 - x) % q == 0 for x in roots)
    data = []
    for u, W in permutations(roots, 2):
        den = (W**2 - 4*u*W + u**2) % q
        assert den
        V = -u*W*(W + u)*pow(den, -1, q) % q
        case = (den, V*(V - 1)*d(V) % q, (W - 2*u)*(2*W - u) % q)
        assert all(case)
        data.append(case)
    assert len(data) == 20
    result = tuple(prod(values) % q for values in zip(*data))
    assert result == expected
    print(f"EXACT: {q}, all {len(data)} ordered distinct fixed pairs, products {result}")


check(181, (144, 25, 100))
check(479, (422, 194, 35))
