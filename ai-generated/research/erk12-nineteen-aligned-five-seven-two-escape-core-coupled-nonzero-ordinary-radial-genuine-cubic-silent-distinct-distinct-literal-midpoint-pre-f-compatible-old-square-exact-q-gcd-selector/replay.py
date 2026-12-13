#!/usr/bin/env python3
"""One held exact Q[r] check of the old compatible determinant loss at t=1/2."""
from fractions import Fraction as Q
from itertools import zip_longest
from math import gcd as igcd, lcm
import resource

if not __debug__:
    raise RuntimeError("checks must not be disabled")
resource.setrlimit(resource.RLIMIT_CPU, (2, 3))
resource.setrlimit(resource.RLIMIT_AS, (128 << 20, 128 << 20))


class P:
    def __init__(self, data=0):
        if isinstance(data, P):
            self.a = data.a
            return
        if isinstance(data, (int, Q)):
            data = (data,)
        a = [Q(x) for x in data]
        while a and a[-1] == 0:
            a.pop()
        assert len(a) <= 12 and all(
            max(x.numerator.bit_length(), x.denominator.bit_length()) <= 4096
            for x in a
        )
        self.a = tuple(a)

    @property
    def degree(self):
        return len(self.a) - 1

    def __bool__(self):
        return bool(self.a)

    def __eq__(self, other):
        return self.a == P(other).a

    def __neg__(self):
        return P(-x for x in self.a)

    def __add__(self, other):
        return P(x + y for x, y in zip_longest(self.a, P(other).a, fillvalue=0))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-P(other))

    def __rsub__(self, other):
        return P(other) + (-self)

    def __mul__(self, other):
        other = P(other)
        if not self or not other:
            return P()
        a = [Q(0)] * (self.degree + other.degree + 1)
        for i, x in enumerate(self.a):
            for j, y in enumerate(other.a):
                a[i + j] += x * y
        return P(a)

    __rmul__ = __mul__

    def __truediv__(self, scalar):
        scalar = Q(scalar)
        assert scalar != 0
        return P(x / scalar for x in self.a)

    def __pow__(self, n):
        assert isinstance(n, int) and 0 <= n <= 7
        out = P(1)
        for _ in range(n):
            out = out * self
        return out

    def primitive(self):
        if not self:
            return []
        den = lcm(*(x.denominator for x in self.a))
        ints = [int(x * den) for x in self.a]
        content = igcd(*ints)
        assert content > 0 and self * den == P(ints)
        if ints[-1] < 0:
            content = -content
        return [x // content for x in ints]


def qrem(a, b):
    assert b
    q = [Q(0)] * max(0, a.degree - b.degree + 1)
    c = list(a.a)
    while len(c) >= len(b.a):
        k = len(c) - len(b.a)
        x = c[-1] / b.a[-1]
        q[k] = x
        for j, y in enumerate(b.a):
            c[k+j] -= x * y
        assert c[-1] == 0
        while c and c[-1] == 0:
            c.pop()
    q, c = P(q), P(c)
    assert q * b + c == a and c.degree < b.degree
    return q, c


def common(a, b):
    x, y, steps = a, b, []
    while y:
        assert len(steps) < 10
        _, z = qrem(x, y)
        steps.append((x.degree, y.degree, z.degree))
        x, y = y, z
    assert x
    d = x / x.a[-1]
    assert not qrem(a, d)[1] and not qrem(b, d)[1]
    return d, steps


def d5(t):
    return 132*t**5-330*t**4+300*t**3-120*t*t+20*t-1


def main():
    t = Q(1, 2)
    A, B = d5(2*t), d5(t)
    b1 = 3-40*t
    b2 = -2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)
    b3 = -528*t**5
    w = 2+2*b1+4*b2+8*b3
    assert (A, B, b1, b2, b3, w) == (1, 0, -17, 31, Q(-33, 2), -40)

    r = P((0, 1))
    z, fr = 2-r, r*r*(2-r)
    h0 = 2+b1*r+b2*r*r+b3*r**3
    h = 2+b1*r+(b2+2*b3)*r*r
    k = 7*r-12
    jh, qh = -2*r*z, w*r*r
    eh = 2*h0-b2*fr-r*h
    gh = h+qh-jh/4
    mh, z0h = qh+2*gh, h*5/2+2*qh-jh/2
    Z = -(10+3*r+46*r*r)/2
    N = -k/2
    C = 4*N/A
    mu = 3+4*b3/A
    kt = (8+mu)*A/4
    g = 4*(h-Z)/A-mu*fr
    ep = g+k*(2*Z-3*eh+jh*3/2+4*h)
    assert h == P((2, -17, -2)) and eh == P((4, -36, 17))
    assert eh-2*h == -r*(2*z+w*r)/2
    assert h0 == h-b3*fr and gh-2*Z == z*N and C == -2*k
    assert -2*w*r*r*Z == 4*z*kt*fr-4*z*h-gh*(w*r*r-2*z*z)
    assert g == P((28, -62, 210, -63)) and ep == P((196, -532, 1651, -777))
    assert g.a[0] == 28 and sum(a*Q(12, 7)**i for i, a in enumerate(g.a)) == Q(75964, 343)

    a0 = mh*(2*z+w*r)-4*w*r*(Z-z0h)
    K = 2*mh*gh+w*r*(mh+4*z0h)*N
    assert K == 4*mh*Z+((2*z+w*r)*mh+4*w*r*z0h)*N
    f5 = r*k*a0+4*mh*g
    g7 = (g+r*k*(w*r+z/2))*K-w*w*r**3*k*(g-k*(h-Z))
    c0 = -(w*r+z/2)*K+2*w*w*r*r*N*(h-Z)
    c1 = 2*z*K+4*w*w*r**3*z*N
    assert r*z*C*a0-8*z*mh*g == -2*z*f5
    assert r*z*C*c0+g*c1 == 2*z*g7
    assert f5 and f5.a[0] != 0 and f5.degree <= 5 and g7.degree <= 7
    raw, steps = common(f5, g7)

    rest, removed = raw, []
    for label, paid in (("r", r), ("z", z), ("h", h), ("k", k),
                        ("g", g), ("e_plus", ep)):
        while rest.degree > 0:
            cut, _ = common(rest, paid)
            if cut.degree == 0:
                break
            new, remainder = qrem(rest, cut)
            assert not remainder and new.degree < rest.degree and new.a[-1] == 1
            rest = new
            removed.append((label, cut.primitive()))
            assert len(removed) <= 5

    assert not qrem(f5, rest)[1] and not qrem(g7, rest)[1]
    print("F primitive ascending", f5.primitive(), "degree", f5.degree)
    print("G primitive ascending", g7.primitive(), "degree", g7.degree)
    print("Euclid degree steps", steps, "raw gcd primitive", raw.primitive())
    print("exact paid cuts", removed, "remaining gcd primitive", rest.primitive())
    print("EMPTY compatible old-square rank loss on the actual midpoint ingress"
          if rest.degree == 0 else "OPEN positive necessary midpoint r support")


if __name__ == "__main__":
    main()
