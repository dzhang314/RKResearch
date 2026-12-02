"""Exact compensated row identities and finite f5 algebra.

Use python -B. No real-valued parsing, low precision, or optional flint dependency.
"""
from itertools import permutations
from math import prod

import sympy as sy


def symbolic():
    x, s, m, v, u = sy.symbols("x s m v u")
    d = m-2*s+4
    q = 2*m-5*s+12
    h = x*x*(2-x)
    h4 = (x-1)*(x-2)*(x*x-s*x+m)
    pn = h+4*(x-1)*(x*x-s*x+m)/q
    ll = -(x-1)*(1+(x+2-s)/(3*d))
    w0 = -x**5/4+5*x**4/4-5*x**3/3
    w1 = (14-3*x*x-3*x)/12
    wh = x*x*(x-1)*(3*x-7)/3
    tv = -((5*m-11*s+20)*x+m)/(3*d*q)
    gv = -(-15*m*m+29*m*s-46*m+(10*m*s-19*s*s+40*m-54*s+160)*x)/(15*d*q)
    gw = -((10*m-25*s+40)*x*x+(-10*m+39*s-60)*x-9*m)/(15*d*q)
    hm = -(x-1)*(4*m-9*s+x+18)/d
    hw = -(x-2)*(x-1)*(x+2-s)/(3*d)
    powers = [
        (x*x-v)/2, (x**3-v)/3, (x**4+(x-2)*v)/4,
        (x**5+(x*x+x-3-ll)*v-u)/5,
    ]
    m1, m2, m3, m4 = powers
    b = sy.Poly(x*h4, x)
    m5 = -sum(b.nth(j)*g for j,g in enumerate(powers,1))
    gv_full = 4*(1-x)*v-m5+2*m4+4*m3-8*m2-hm*v
    gw_full = m4-11*m3/3+3*m2-(1-x)*v/3-hw*v
    equal = lambda lhs,rhs: sy.cancel(lhs-rhs) == 0
    assert equal(w0+w1*h, wh)
    assert equal(w0+(w1-ll)*pn, h4*tv)
    assert equal(gv_full.subs({v:pn,u:0}), h4*gv)
    assert equal(gw_full.subs({v:pn,u:0}), h4*gw)
    assert equal(gv_full.diff(u), (1+s)/5)
    assert equal(gw_full.diff(u), -sy.Rational(1,5))
    pivot = 5*m-11*s+20
    assert equal(gv.subs(x,-m/pivot), m*(5*m-10*s+18)/(q*pivot))
    assert equal(w0, -x**3*(3*x*x-15*x+20)/12)


class Residue:
    """Small element of F_p[t]/(f), with f monic of degree 3."""

    def __init__(self, model, value):
        self.model = model
        self.p = (value if isinstance(value,sy.Poly) else model.poly(value)) % model.f

    def cast(self, x):
        if isinstance(x,Residue):
            assert x.model is self.model
            return x
        return Residue(self.model,x)

    def __add__(self, x):
        return self.cast(self.p+self.cast(x).p)

    __radd__ = __add__

    def __neg__(self):
        return self.cast(-self.p)

    def __sub__(self, x):
        return self+-self.cast(x)

    def __rsub__(self, x):
        return self.cast(x)+-self

    def __mul__(self, x):
        return self.cast(self.p*self.cast(x).p)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n < 0:
            return (1/self)**(-n)
        return prod([self]*n,start=self.cast(1))

    def __truediv__(self, x):
        return self*self.cast(sy.invert(self.cast(x).p, self.model.f))

    def __rtruediv__(self, x):
        return self.cast(x)/self

    def norm(self):
        return int(self.model.f.resultant(self.p)) % self.model.prime


class Model:
    def __init__(self, prime, roots, a, e):
        self.prime, self.a, self.e = prime, a, e
        t = sy.Symbol("t")
        self.t = t
        self.poly = lambda expr: sy.Poly(expr,t,modulus=prime)
        self.P = prod(self.poly(t-r) for r in roots if r not in (a,e))
        self.s1, self.s2, self.s3 = -self.P.nth(2), self.P.nth(1), -self.P.nth(0)
        self.F = self.poly(20*t**3-8*self.s1*t*t+3*self.s2*t-self.s3)
        self.f = self.F.monic()
        self.AA = self.poly(t**3)+self.P

    def elt(self, value):
        return Residue(self,value)


def models(prime):
    t = sy.Symbol("t")
    d5 = sy.Poly(132*t**5-330*t**4+300*t**3-120*t*t+20*t-1,t,modulus=prime)
    roots = [r for r in range(prime) if not d5.eval(r)]
    assert d5.degree() == len(roots) == 5
    return [Model(prime,roots,a,e) for a,e in permutations(roots,2)]


def eighth_check(model):
    p, t = model.poly, model.t
    f, P, AA = model.F, model.P, model.AA
    G = 18*AA+p(-10*t*model.s2+15*model.s3)
    def C(z):
        return p(t**3*P.eval(z))-P*p(z*z*(2*t-z))
    ca, ce = C(model.a), C(model.e)
    assert (f.degree(),G.degree(),ca.degree(),ce.degree(),AA.degree()) == (3,3,4,4,3)
    return f.resultant(G), f.eval(model.a), f.eval(model.e), f.resultant(ca), f.resultant(ce), f.resultant(AA)


def products(rows, prime):
    assert len(rows) == 20
    rows = [[int(x)%prime for x in row] for row in rows]
    assert all(all(row) for row in rows)
    return tuple(prod(col)%prime for col in zip(*rows))
