"""Certify the original cubic discriminants by exact rational intervals."""
from fractions import Fraction as F
from itertools import permutations


class Interval:
    def __init__(self, a, b=None):
        self.a, self.b = F(a), F(a if b is None else b)
        assert self.a <= self.b

    def __add__(self, other):
        other = other if isinstance(other, Interval) else Interval(other)
        return Interval(self.a+other.a, self.b+other.b)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.b, -self.a)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        other = other if isinstance(other, Interval) else Interval(other)
        v = [u*w for u in (self.a, self.b) for w in (other.a, other.b)]
        return Interval(min(v), max(v))

    __rmul__ = __mul__

    def __pow__(self, n):
        out = Interval(1)
        for _ in range(n):
            out *= self
        return out

    def sign(self):
        return 1 if self.a > 0 else -1 if self.b < 0 else 0


def val(coefficients, x):
    value = 0
    for c in coefficients:
        value = value*x+c
    return value


def main():
    d5 = [132, -330, 300, -120, 20, -1]
    lo = [84888051860716535, 265575603264642893, 500000000000000000,
          734424396735357106, 915111948139283464]
    roots = []
    for i, z in enumerate(lo):
        a, b = F(z, 10**18), F(z+1, 10**18)
        if i == 2:
            b = a
            assert val(d5, a) == 0
        else:
            assert val(d5, a)*val(d5, b) < 0
        roots.append(Interval(a, b))
    assert all(l.b < r.a for l, r in zip(roots, roots[1:]))

    negative, positive = [], []
    for i, j in permutations(range(5), 2):
        a = roots[i]
        u, v, w = [r for k, r in enumerate(roots) if k not in (i, j)]
        P = [Interval(1), -u-v-w, u*v+u*w+v*w, -u*v*w]
        t = a*F(1, 2)
        p = val(P, a)
        A, B, C, D = 4*t**3-p, 4*t**3*P[1]+a*p, 4*t**3*P[2], 4*t**3*P[3]
        assert A.sign()
        delta = B**2*C**2-4*A*C**3-4*B**3*D-27*A**2*D**2+18*A*B*C*D
        assert delta.sign()
        (negative if delta.sign() < 0 else positive).append((i+1, j+1))
    assert negative == [(1, 2), (1, 3), (1, 4), (1, 5), (2, 1),
                        (4, 5), (5, 1), (5, 2), (5, 3), (5, 4)]
    print("negative", negative)
    print("positive", positive)


if __name__ == "__main__":
    main()
