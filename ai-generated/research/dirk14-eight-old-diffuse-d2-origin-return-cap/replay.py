"""Exact regular and polar elimination on the original earliest-return rows."""
from pathlib import Path
import sys

from sympy import Poly, Rational, expand, fraction, gcd, invert, rem, resultant, symbols

pre = Path(__file__).resolve().parent.parent / "dirk14-eight-old-diffuse-d2-origin-return-prefix"
sys.path.insert(0, str(pre))
from causal import (F, build, defect, ev, head, one, primitive, r,
                    read_mark, t, verify, x, zero)

sr, sx = symbols("r x")
D = r*r - 4*r + 1
E = 5*r*r - 14*r + 5
J = r*r - 3*r + 1
z = -r*(r+1)/D
guard = r*(r-1)*(r+1)*(r-2)*(2*r-1)*D*E


def coefficients(ts, sites, hs, mark, j, y):
    c = read_mark(ts, sites, hs, j, y)
    c[1] -= ev(mark, y)
    return c


def clear(cc, l, n):
    # Multiply the marked residual by l^2 using l*h=-n. This is
    # necessary even when l=0, and never divides by the new height pivot.
    c0, c1, c2 = cc
    return c0*l*l - c1*n*l + c2*n*n


def check_guards(values):
    for f in values:
        den = Poly(f.denom.as_expr(), sr, sx)
        assert den.degree(sx) == 0
        assert den.total_degree() < 16
        assert (Poly(guard.numer.as_expr(), sr, sx)**16).rem(den).is_zero


def modulo(value, p):
    n, d = fraction(value.as_expr())
    return rem(rem(n, p, sr)*invert(d, p, sr), p, sr)


def first():
    # Here x is the initially unknown h at the second proper site r.
    k = (x-r**3/6)/(1-r)
    d = r/2-k/r
    assert k + d*r**3 - r**4/4 - x*(1+r+(one/2-r)*r) == r*(r**3-2*r*r+12*r*x-6*x)/12
    assert (r**3-2*r*r).evaluate(r, F.domain.convert(Rational(1, 2))) != F.domain.zero

    xs, hs, _, ts, marks = head()
    c = t*(t-1)*(t-r)
    l = defect(ts, (t-x)*c, x)
    n = primitive((t-x)*c, x)
    mark = coefficients(ts, xs[:3], hs[:3], marks[1], 1, x)
    qlin = D*x+r*(r+1)
    assert clear(mark, l, n) == x**5*(r-x)*(x-1)*qlin**2/(200*(r-2)**2*(2*r-1))
    assert ev(c, z) == -r*r*(r+1)*(r-1)**2*(r-2)*(2*r-1)/D**3

    lz = defect(ts, (t-z)*c, z)
    nz = primitive((t-z)*c, z)
    hz = -r*r*(r-2)*(r+1)*E/(6*D**3)
    assert lz == 3*r*r*(r+1)**2*J/(10*(r-2)*D**2)
    assert nz + lz*hz == zero

    # This is the original undivided marked equation at the polar pair.
    m0, m1, m2 = coefficients(ts, xs[:3], hs[:3], marks[1], 1, z)
    p = J.numer.as_expr()
    assert modulo(hz, p) == sr/3 - Rational(1, 2)
    assert modulo(m2, p) == 1 - 3*sr/2
    assert modulo(m0-m2*hz**2, p) == modulo(m1+2*m2*hz, p) == 0
    assert gcd(p, 2-3*sr) == 1
    assert gcd(p, guard.numer.as_expr()) == 1

    # If hz=0 at an overlap, *actual* fifth scalar read is pure.
    # Its degree-five hull-times-t primitive must then vanish, but does not.
    pure = primitive(t*(t-z)*c, z)
    assert pure == -r**5*(r-2)*(r+1)**4*(2*r-1)*J/(15*D**6)
    assert gcd(pure.numer.as_expr(), E.numer.as_expr()) == 1
    print("Exact second height forcing, separated third label and height, original polar square, and zero-height overlap rejection.")
    return z, hz


def second():
    z, hz = first()
    xs, hs, rows, ts, marks = build()
    assert xs[-1] == z and hs[-1] == hz
    verify(xs, hs, rows, ts, marks)
    vals = xs+hs+[v for a in rows for v in a]+[v for p in ts+marks for v in p.values()]
    check_guards(vals)

    sites = [zero, one, r, z]
    heights = [hs[i] for i in [0, 1, 2, 4]]
    c = t*(t-1)*(t-r)*(t-z)
    l = defect(ts, (t-x)*c, x)
    n = primitive((t-x)*c, x)
    fac = -x**5*(x-1)*(x-r)*(D*x+r*(r+1))**3
    den = 300*(r-2)**2*(2*r-1)*D**2*E**2
    ps = []
    for j in [1, 2]:
        marked = coefficients(ts, sites, heights, marks[j], j, x)
        a = clear(marked, l, n)*den*2**(j-1)/fac
        assert a.denom == F.ring.one
        ps.append(a.numer.as_expr())
    p, q = ps
    assert Poly(p, sx).degree() == 1 and Poly(q, sx).degree() == 2
    assert expand(resultant(p, q, sx) - (10*sr**2*(sr-2)**3*(sr-1)**2*(sr+1)**2*(2*sr-1)**3*(sr**2-4*sr+1)**3)) == 0
    print("Original Xh and X^2h sixth-row reads have a nonzero resultant at every prior guard, including a zero new scalar pivot.")


if __name__ == "__main__":
    second()
