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
    x, y, a, d, h = symbols(5)
    v = Q(1,2)*x
    gamma = Q(1,80)*a*x**4
    cubic = 12*a*v*(v-x)*(v-y)*h - d*y**2*(2*x-y)
    quartic = 120*gamma*h - d*y**2*(6*y**2-15*x*y+10*x**2)
    assert x**2*cubic - (2*y-x)*quartic == 12*d*y**2*(y-x)**3
    u, v, x, t, s, b = symbols(6)
    own_times_v = Q(1,2)*b*v**2-t*u-s*x
    S = [None, Q(1,2)*b*v**2] + [own_times_v*v**(k-1)+t*u**k+s*x**k for k in (2,3,4)]
    D = [None,None,0] + [S[j-1]-Q(1,j)*b*v**j for j in (3,4,5)]
    assert D[4] == (v+x)*D[3]+Q(1,12)*b*v**3*(v-2*x)+t*u*(u-v)*(u-x)
    assert D[5] == (v+x)*D[4]-v*x*D[3]+Q(1,60)*b*v**4*(3*v-5*x)+t*u**2*(u-v)*(u-x)
    B0,W0,r,B1,W1,d0,d1,d5,a,v,G = symbols(11)
    delta = B1-r*B0
    eps = B1*W1-r*B0*W0
    assert (G*v*B1*W1+d5*r)-r*(G*v*B0*W0+d5) == G*v*eps
    assert (a*v*B1*W1+d1*r)-r*(a*v*B0*W0+d1) == a*v*eps
    assert delta == B1-r*B0
else:
    def multiply(A,B):
        C=[Q(0)]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B):
                C[i+j]+=a*b
        return C
    def integral(A,s):
        return sum(c*s**(j+1)/(j+1) for j,c in enumerate(A))
    for v,y in product(map(Q,range(-3,4)),repeat=2):
        x=2*v
        if not v or not y or y in (v,x):
            continue
        a=Q(11,9); gamma=a*x**4/80
        p=multiply(multiply([0,1],[-x,1]),[-y,1])
        P=integral(p,y)
        Qp=integral([0]+p,y)
        pv=sum(c*v**j for j,c in enumerate(p))
        for d in map(Q,[-3,0,5]):
            h=d*P/(a*y*pv)
            # Independent pure linear solve of the cubic read followed by its next residual.
            assert a*y*h*pv == d*P
            residual=a*y*h*pv*v-d*Qp-gamma*y*h
            assert (residual == 0) == (d == 0)
            if d == 0:
                assert h == 0
    for u,v,x,t,s,b in product(map(Q,[-2,0,1,3]),repeat=6):
        if not v:
            continue
        own=(b*v**2/2-t*u-s*x)/v
        moment=lambda j: own*v**j+t*u**j+s*x**j
        D3=moment(2)-b*v**3/3
        D4=moment(3)-b*v**4/4
        D5=moment(4)-b*v**5/5
        assert D4 == (v+x)*D3+b*v**3*(v-2*x)/12+t*u*(u-v)*(u-x)
        assert D5 == (v+x)*D4-v*x*D3+b*v**4*(3*v-5*x)/60+t*u**2*(u-v)*(u-x)
    for q in [Q(-1),Q(0),Q(2,5),Q(3)]:
        for b,w in [(Q(-3),Q(-4)),(Q(0),Q(2)),(Q(5),Q(7))]:
            B,W,L,V,G=Q(3),Q(-4),Q(9),Q(3,7),Q(-11)
            residual=(L*q+G*V*b*w)-q*(L+G*V*B*W)
            assert residual==G*V*(b*w-q*B*W)
print('homogeneous calibrated cubic, actual three-input D4/D5 identities, and local-baseline cancellation checked exactly')
