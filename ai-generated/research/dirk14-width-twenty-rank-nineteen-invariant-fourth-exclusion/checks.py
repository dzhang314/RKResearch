from fractions import Fraction as F
from itertools import permutations
import sys


def evaluate(poly, x):
    return sum(F(c) * x**i for i, c in enumerate(poly))


def primitive(poly, x):
    return sum(F(c) * x**(i + 1) / (i + 1) for i, c in enumerate(poly))


def det2(a, b, e):
    p = [0] * e + [a * b, -a - b, 1]
    q = [0] + p
    return primitive(p, a) * primitive(q, b) - primitive(q, a) * primitive(p, b)


def root_fixture(a, b, t, k, m):
    # Two affine errors with a common zero at a retained row t.
    p, q = (-t * k, k), (-t * m, m)
    assert evaluate(p, t) == evaluate(q, t) == 0
    assert p[0] * q[1] - p[1] * q[0] == 0
    for s in (a, b):
        assert evaluate(tuple(m * i - k * j for i, j in zip(p, q)), s) == 0


def quotient_fixture():
    # Eliminate the first two pivots into later same-clock rows.
    clocks = (0, 2, 0, -1, 2, 3)
    reduce = lambda u: (u[0] + u[2], u[3], u[1] + u[4], u[5])
    v = (F(3), F(-5), F(-1), F(2), F(6), F(-4))
    local = (F(-1), F(-11), F(1), F(0), F(11), F(0))
    assert reduce(local) == (0, 0, 0, 0)
    # Abstract test of a diagonal identity with p=2, S=1, L(0)=1.
    l = lambda x: 1 + x * x
    h = tuple((l(x) * w - u) / 2 for x, w, u in zip(clocks, v, local))
    retained = (0, -1, 2, 3)
    rv, rh = reduce(v), reduce(h)
    assert rv[0] == 2 and rh[0] == 1
    assert all(l(x) * w == 2 * z for x, w, z in zip(retained, rv, rh))
    for j in range(7):
        assert sum(w * x**j for x, w in zip(clocks, v)) == sum(
            w * x**j for x, w in zip(retained, rv)
        )


def symbolic():
    import sympy as s
    x, a, b, t, k, m = s.symbols("x a b t k m")
    for e, den in ((0, 24), (1, 120)):
        p = x**e * (x-a) * (x-b)
        j, jp = s.integrate(p, x), s.integrate(x*p, x)
        d = s.det(s.Matrix([[j.subs(x, z), jp.subs(x, z)] for z in (a, b)]))
        assert s.expand(d - a**(e+2)*b**(e+2)*(a-b)**3/den) == 0
    assert s.expand(s.det(s.Matrix([[-t*k, k], [-t*m, m]]))) == 0


def direct():
    for a, b in permutations((-7, -3, -1, 1, 2, 5, 9), 2):
        for e, den in ((0, 24), (1, 120)):
            assert det2(a, b, e) == F(a**(e+2)*b**(e+2)*(a-b)**3, den)
        for t in (-11, 0, 4):
            root_fixture(a, b, t, F(2, 3), F(-7, 9))


if __name__ == "__main__":
    mode, = sys.argv[1:]
    assert mode in ("standard", "direct")
    (symbolic if mode == "standard" else direct)()
    quotient_fixture()
    print("two-primitive determinants: 24 and 120")
    print("affine common-root refund: rank at most one")
    print("causal same-clock weighted origin: nonzero retained head")
