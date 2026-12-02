"""Exact third-failure degree-drop receipt; all fourth rows tested in F_p^2."""

from itertools import permutations
from math import isqrt, prod

import sympy as sy


def symbolic():
    a, w, z, R = sy.symbols("a w z R")
    one = sy.Integer(1)

    def J(x, b):
        return x**2 * (x/3 - b/2)

    def P(x, b):
        return x * (x - b)

    def JB(x):
        return x**2 * (x**2/4 - (1+w)*x/3 + w/2)

    Lq = (-J(one, one)*(w-z) - R*J(w, one)*(z-1))/(w-1)
    Lb = (-JB(one)*(w-z) - R*JB(w)*(z-1))/(w-1)
    rhoz = -Lb/JB(z)
    n32 = (rhoz*J(z, one) + Lq)/(R*P(w, one))
    n31 = (rhoz*J(z, a) - J(one, a) - R*P(w, a)*n32)/P(one, a)
    n21 = (R*J(w, a) - J(one, a))/P(one, a)
    defect = sy.factor(n31+n32-n21*(z-1)/(w-1))
    Q = (w**4*(z-w)*R**2
         + (2*w**3*z+w**3-6*w**2*z+w**2+2*w*z)*R + z-1)
    expected = -(z-w)*(z-1)*Q/(2*R*w*(w-1)**2*(3*z*z-4*(w+1)*z+6*w))
    assert sy.cancel(defect-expected) == 0
    print("EXACT: normalized third row gives the specified monic-up-to-unit quadratic")


def d(x):
    return ((((132*x-330)*x+300)*x-120)*x+20)*x-1


def verify(prime, expected):
    p = prime
    assert all(p % n for n in range(2, isqrt(p)+1)) and 132 % p
    roots = [x for x in range(p) if d(x) % p == 0]
    assert len(roots) == 5 and not {0, 1}.intersection(roots)
    assert all(d(1-x) % p == 0 for x in roots)
    squares = {i*i % p: i for i in range(p)}
    nonres = next(i for i in range(2, p) if i not in squares)

    class F:
        # F_p[epsilon], epsilon**2 = nonres (an irreducible quadratic).
        __slots__ = ("x", "y")

        def __init__(self, x=0, y=0):
            self.x, self.y = x % p, y % p

        def __add__(self, rhs):
            rhs = F(rhs) if type(rhs) is int else rhs
            return F(self.x + rhs.x, self.y + rhs.y)

        __radd__ = __add__

        def __neg__(self):
            return F(-self.x, -self.y)

        def __sub__(self, rhs):
            return self + (-rhs)

        def __rsub__(self, lhs):
            return (-self) + lhs

        def __mul__(self, rhs):
            rhs = F(rhs) if type(rhs) is int else rhs
            return F(self.x*rhs.x + nonres*self.y*rhs.y,
                     self.x*rhs.y + self.y*rhs.x)

        __rmul__ = __mul__

        def norm(self):
            return (self.x**2 - nonres*self.y**2) % p

        def __truediv__(self, rhs):
            rhs = F(rhs) if type(rhs) is int else rhs
            assert rhs.norm()
            return self * F(rhs.x, -rhs.y) * pow(rhs.norm(), -1, p)

        def __rtruediv__(self, lhs):
            return F(lhs) / self

        def __pow__(self, n):
            assert type(n) is int and n >= 0
            value = F(1)
            for _ in range(n):
                value = value*self
            return value

        def __bool__(self):
            return bool(self.x or self.y)

    def add(receipt, value):
        assert value and value.norm()
        receipt.append(value.norm())

    one = F(1)
    leading, third_primitive, ratio2, ratio3 = [], [], [], []
    raw, fixed, repeat = [], [], []
    for U, W, Z in permutations(roots, 3):
        w, z = F(W)/U, F(Z)/U

        def q(x):
            return x*(x-1)

        def b(x):
            return x*(x-1)*(x-w)

        def jq(x):
            return x**2*(x/3-one/2)

        def jb(x):
            return x**2*(x**2/4-(w+1)*x/3+w/2)

        A = w**4*(z-w)
        B = 2*w**3*z+w**3-6*w**2*z+w**2+2*w*z
        C = z-1
        add(leading, A)
        add(third_primitive, jb(z))
        discr = B**2-4*A*C
        assert discr.y == 0
        if discr.x in squares:
            e = F(squares[discr.x])
        else:
            e = F(0, squares[discr.x*pow(nonres, -1, p) % p])
        assert not (e**2-discr)
        for R in [(-B+e)/(2*A), (-B-e)/(2*A)]:
            assert not (A*R**2+B*R+C)
            add(ratio2, R)

            def Lq(x):
                return (-jq(one)*(w-x)-R*jq(w)*(x-1))/(w-1)

            def Lb(x):
                return (-jb(one)*(w-x)-R*jb(w)*(x-1))/(w-1)

            rhoz = -Lb(z)/jb(z)
            add(ratio3, rhoz)
            n32 = (rhoz*jq(z)+Lq(z))/(R*q(w))
            tau = n32*(w-1)/((z-1)*(z-w))
            for aa in roots:
                if aa == U:
                    continue
                a = F(aa)/U

                def S(x):
                    return x*(x-a)

                def js(x):
                    return x**2*(x/3-a/2)

                sigma = (-js(one)+R*js(w))/(S(one)*(w-1))

                def solve(r0, r1, r2):
                    n3 = r2/(rhoz*b(z))
                    n2 = (r1-rhoz*q(z)*n3)/(R*q(w))
                    n1 = (r0-R*S(w)*n2-rhoz*S(z)*n3)/S(one)
                    return n1, n2, n3

                def f0(x):
                    n1, n2, n3 = solve(-js(one), Lq(x), Lb(x))
                    return (n1+n2+n3-sigma*(x-1),
                            (w-1)*n2+(z-1)*n3-tau*(x-1)*(x-w))

                def f1(x):
                    n1, n2, n3 = solve(js(x), jq(x), jb(x))
                    return n1+n2+n3, (w-1)*n2+(z-1)*n3

                f_at_0, f_at_1, f_at_2 = f0(F(0)), f0(F(1)), f0(F(2))
                c = f_at_0[0]
                d1 = f_at_1[0]-c
                assert not (f_at_2[0]-c-2*d1)
                e0 = f_at_0[1]
                e2 = (f_at_2[1]-2*f_at_1[1]+e0)/2
                e1 = f_at_1[1]-e0-e2
                add(raw, e2*c*c-e1*c*d1+e0*d1*d1)
                for ff in roots:
                    if ff in (U, W, Z):
                        continue
                    x = F(ff)/U
                    A0, M0 = f0(x)
                    A1, M1 = f1(x)
                    add(fixed, A0*M1-M0*A1)
                for x in (one, w, z):
                    A1, M1 = f1(x)
                    add(repeat, A1 if A1 else M1)

    data = [leading, third_primitive, ratio2, ratio3, raw, fixed, repeat]
    assert [len(x) for x in data] == [60, 60, 120, 120, 480, 960, 1440]
    result = tuple(prod(x) % p for x in data)
    if expected is not None:
        assert result == expected
    print(f"EXACT: {p}, epsilon²={nonres}, base and 480/960/1440 norms {result}")


symbolic()
verify(181, (27, 62, 1, 27, 9, 45, 44))
verify(479, (110, 63, 1, 324, 397, 338, 197))
