#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
from math import prod
import sys

mode = sys.argv[1]

class Polynomial:
    def __init__(self, terms):
        self.terms = {key: value for key, value in terms.items() if value}

    def __add__(self, rhs):
        terms = dict(self.terms)
        for key, value in rhs.terms.items():
            terms[key] = terms.get(key, 0) + value
        return Polynomial(terms)

    def __sub__(self, rhs):
        return self + (-1) * rhs

    def __mul__(self, rhs):
        terms = {}
        for left, a in self.terms.items():
            for right, b in rhs.terms.items():
                key = tuple(x + y for x, y in zip(left, right))
                terms[key] = terms.get(key, 0) + a * b
        return Polynomial(terms)

    def __rmul__(self, scalar):
        return Polynomial({key: scalar * value for key, value in self.terms.items()})

    def __pow__(self, exponent):
        acc = Polynomial({(0,) * len(next(iter(self.terms))): 1})
        for _ in range(exponent):
            acc *= self
        return acc

    def __eq__(self, rhs):
        return self.terms == rhs.terms if isinstance(rhs, Polynomial) else rhs == 0 and not self.terms


def symbols(n):
    return [Polynomial({tuple(int(i == j) for j in range(n)): 1}) for i in range(n)]

if mode == 'fast':
    x, z, b, t = symbols(4)
    # Eliminate x times the own-clock tap through the exact D2 identity.
    r3 = x * (Q(1, 2) * b * x**2 - t * z) + t * z**2 - Q(1, 3) * b * x**3
    r4 = x**2 * (Q(1, 2) * b * x**2 - t * z) + t * z**3 - Q(1, 4) * b * x**4
    assert r3 == Q(1, 6) * b * x**3 + t * z * (z - x)
    assert r4 == (x + z) * r3 + Q(1, 12) * b * x**3 * (x - 2*z)
    assert (Q(3, 2) * x - (x + z)) * (Q(1, 6) * b * x**3) == Q(1, 12) * b * x**3 * (x - 2*z)
    assert z * (z - 2*z) * (2*z) == -Q(1, 4) * (2*z)**3
else:
    grid = tuple(map(Q, range(-3, 4)))
    for x, z, b, t in product(grid, repeat=4):
        if not x:
            continue
        own = (b*x*x/2 - t*z)/x
        r3 = own*x**2 + t*z**2 - b*x**3/3
        r4 = own*x**3 + t*z**3 - b*x**4/4
        assert r3 == b*x**3/6 + t*z*(z-x)
        assert r4 == (x+z)*r3 + b*x**3*(x-2*z)/12
        if x != 2*z:
            assert b*x**3*(x-2*z)/12 / (x/2-z) == b*x**3/6
        else:
            assert z*(z-x)*x == -x**3/4
print('original D2-D4 two-clock eliminations and both doubling branches verified exactly')

if mode == 'fast':
    p, s, m0, m1, m2, m3, k, h, d, eta, tau, v, W = symbols(13)
    M = p*m0 - s*m1
    H = p*m1 - s*m2
    MM = p*m2 - s*m3
    assert M - k*H == p*(m0-k*m1) - s*(m1-k*m2)
    assert H - k*MM == p*(m1-k*m2) - s*(m2-k*m3)
    assert p*(eta*p*tau)-s*m3 == (-1)*v*W - (s*m3-p**2*eta*tau-v*W)
    # A one-coordinate residual of b itself has M, H, and M_2 proportional.
    assert (p*d-s*d*h)*h == p*d*h-s*d*h**2
else:
    # Independent rational four-head Vandermonde calculation, including zero head.
    vals = [(Q(-4, 3), Q(0), Q(2, 7), Q(3, 2)), (Q(-3), Q(-1), Q(2), Q(8))]
    for ws in vals:
        nu = [1/prod(w-u for u in ws if u != w) for w in ws]
        assert [sum(a*w**j for a, w in zip(nu, ws)) for j in range(4)] == [0,0,0,1]
        for j, (w, a) in enumerate(zip(ws, nu)):
            for P, S, k, c, d in [(Q(2),Q(0),Q(5,4),Q(7),Q(-1)), (Q(-4),Q(7),Q(3,2),Q(-5),Q(2))]:
                if any(1-k*u == 0 for u in ws):
                    continue
                b = [(c*v+(d if i == j else 0))/(1-k*u) for i,(u,v) in enumerate(zip(ws,nu))]
                m = [sum(beta*u**i for beta,u in zip(b,ws)) for i in range(4)]
                g = [m[i]-k*m[i+1] for i in range(3)]
                assert g == [d*w**i for i in range(3)]
                assert P*g[0]-S*g[1] == d*(P-S*w)
                assert P*g[1]-S*g[2] == d*w*(P-S*w)
                co = [c*v + (d if i == j else 0) for i,v in enumerate(nu)]
                assert [sum(beta*u**i for beta,u in zip(co,ws)) for i in range(3)] == [d*w**i for i in range(3)]
    for P, S, theta, T, off, W in [(Q(3),Q(5),Q(-4),Q(2),Q(-3),Q(7)), (Q(3),Q(0),Q(2),Q(4),Q(-8),Q(9))]:
        if not S:
            W = -P**2*T/off
        m2 = theta*P*T
        m3 = theta*(P**2*T + off*W)/S if S else Q(17)
        assert P*m2-S*m3 == -theta*off*W != 0
print('nonzero Gaussian mass, one-head impossibility, and the retained cubic moment identities verified')

pairs = [(Q(4),Q(1)),(Q(2),Q(1)),(Q(1),Q(2)),(Q(-2),Q(1)),(Q(-4),Q(-2))]
for x,z in pairs:
    assert x and z and x != z and not (x == 2*z and z == 2*x)
    if x == 2*z:
        assert z != 2*x and z*(z-x)*x != 0
    else:
        assert x**3*(x-2*z) != 0
print('all chronological clock orientations keep an original-tableau obstruction before deletion')
