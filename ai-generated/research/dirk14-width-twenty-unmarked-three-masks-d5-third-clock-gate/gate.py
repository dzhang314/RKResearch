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
    x, z, y, b, t, a, w = symbols(7)
    sx = Q(1,2)*b*x**2 - t*z
    r3 = sx*x + t*z**2 - Q(1,3)*b*x**3
    r4 = sx*x**2 + t*z**3 - Q(1,4)*b*x**4
    r5 = sx*x**3 + t*z**4 - Q(1,5)*b*x**5
    assert r5 == (x+z)*r4 - x*z*r3 + Q(1,60)*b*x**4*(3*x-5*z)
    prior = Q(1,120)*b*x**5
    assert prior == Q(1,60)*b*x**4*(3*x-Q(5,2)*x)
    z = Q(1,2)*x
    JP = Q(1,12)*y**3*(2*x-y)
    JXP = Q(1,60)*y**4*(5*x-3*y)
    D = 6*y**2 - 15*x*y + 10*x**2
    assert 120*(z*JP-JXP) == y**3*D
    assert (2*y-x)*D - x**2*(2*x-y) == 12*(y-x)**3
    R3 = 12*a*z*(z-x)*(z-y)*w - y**2*(2*x-y)
    R5 = Q(3,2)*a*x**4*w - y**2*D
    assert x**2*R3 - (2*y-x)*R5 == 12*y**2*(y-x)**3
    assert 10*x**2-10*x*y+3*y**2 == 10*(x-Q(1,2)*y)**2 + Q(1,2)*y**2
else:
    def multiply(A, B):
        C = [Q(0)]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B):
                C[i+j] += a*b
        return C
    def integrate(A, y):
        return sum(a*y**(i+1)/(i+1) for i,a in enumerate(A))
    n4 = 0
    for x,z,b,t in product(map(Q,range(-3,4)),repeat=4):
        if not x:
            continue
        own=(b*x*x/2-t*z)/x
        R=[None,None,None]+[own*x**k+t*z**k-b*x**(k+1)/(k+1) for k in (2,3,4)]
        assert R[5]-(x+z)*R[4]+x*z*R[3] == b*x**4*(3*x-5*z)/60
        n4+=1
    assert n4 == 6*7**3
    for x,y in product(map(Q,range(-4,5)),repeat=2):
        if not x or not y:
            continue
        z=x/2
        P=multiply(multiply([0,1],[-x,1]),[-y,1])
        JP=integrate(P,y); JXP=integrate([Q(0)]+P,y)
        D=120*(z*JP-JXP)/y**3
        assert D == 6*y*y-15*x*y+10*x*x
        calibrated_aw=2*y*y*D/(3*x**4)
        degree_three_after_calibration=calibrated_aw*y*z*(z-x)*(z-y)-JP
        assert degree_three_after_calibration == y**3*(y-x)**3/x**2
        assert (degree_three_after_calibration == 0) == (y == x)
        strictly_signed=integrate(multiply(P,[-x,1]),y)
        assert strictly_signed == -y**3*(10*(x-y/2)**2+y*y/2)/60
        assert strictly_signed
print('true fifth residual recurrence, doubly calibrated third-pivot cubic, and signed primitive checked exactly')

if mode == 'fast':
    u,v,y,A,B = symbols(5)
    f=u*(u-y)*(2*u-y)
    g=v*(v-y)*(2*v-y)
    assert f == u*y**2 - 3*u**2*y + 2*u**3
    assert g == v*y**2 - 3*v**2*y + 2*v**3
    assert f*A+g*B == (A*u+B*v)*y**2-3*(A*u**2+B*v**2)*y+2*(A*u**3+B*v**3)
else:
    for u,v in product(map(Q,range(-5,6)),repeat=2):
        if not u or not v or u == v:
            continue
        # Top-two coefficient matrix of the two supported quadratics.
        assert u*(-3*v*v)-v*(-3*u*u) == 3*u*v*(u-v) != 0
print('paid first-two tap shapes give a nonzero third-clock quadratic in both physical cells')
