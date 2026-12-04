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
    u,v,x,b,t = symbols(5)
    ownv = Q(1,2)*b*v**2-t*u
    d3 = v*ownv+t*u**2-Q(1,3)*b*v**3
    d4 = v**2*ownv+t*u**3-Q(1,4)*b*v**4
    assert d4 == (u+v)*d3+Q(1,12)*b*v**3*(v-2*u)
    calibration=u*(u-v)*(u-Q(1,2)*v)
    assert calibration-u*(u-v)*(u-x)==u*(u-v)*(x-Q(1,2)*v)
    # At a terminal-zero target p with three earlier numerical labels,
    # the cubic probe annihilates all but the u-clock tap, and cubic and S3 agree.
    coeff_u=u**3-(v+x)*u**2+v*x*u
    assert coeff_u==u*(u-v)*(u-x)
    # Factor of the anchored fourth-knot determinant and exact primitives.
    X,=symbols(1)
    one=Polynomial({(0,):1})
    V=(X-one)*(X**2-X+Q(1,5)*one)
    Vp=3*X**2-4*X+Q(6,5)*one
    P1=(X-one)
    A1=Q(1,10)*P1
    B1=-Q(1,10)*one
    A2=Q(1,30)*P1*(5*X-one)
    B2=-Q(1,15)*(5*X-3*one)
    intdiv=lambda p: Polynomial({(j-1,):c/Q(j+1) for (j,),c in p.terms.items()})
    assert intdiv(X*V)==A1*Vp+B1*V
    assert intdiv(X**2*V)==A2*Vp+B2*V
    assert V*(B1*A2-B2*A1)==Q(1,300)*P1**3*(5*X**2-5*X+one)
else:
    # Independent rational check via the original two-node scalar read.
    for u,v in product(map(Q,[-4,-1,1,2,3,5]),repeat=2):
        if u==v: continue
        b=Q(-7,5)
        t=-b*v**3/(6*u*(u-v))
        own=(b*v*v/2-t*u)/v
        d3=t*u*u+own*v*v-b*v**3/3
        d4=t*u**3+own*v**3-b*v**4/4
        assert d3==0
        assert d4/t==u*(u-v)*(u-v/2)
        x=v/2
        assert u*(u-v)*(u-x)==d4/t
        assert x**3*(2*v-x)/12
    def integrate_div(j,x):
        V=[-Q(1,5),Q(6,5),Q(-2),Q(1)]
        return sum(c*x**(n+j-1)/(n+j+1) for n,c in enumerate(V))
    for x in map(Q,[-5,-1,0,1,2,5,9]):
        v=(x-1)*(x*x-x+Q(1,5))
        vp=3*x*x-4*x+Q(6,5)
        a1=(x-1)/10; b1=-Q(1,10)
        a2=(x-1)*(5*x-1)/30; b2=-(5*x-3)/15
        assert integrate_div(1,x)==a1*vp+b1*v
        assert integrate_div(2,x)==a2*vp+b2*v
        assert v*(b1*a2-b2*a1)==(x-1)**3*(5*x*x-5*x+1)/300
print('literal terminal scalar calibration and anchored fourth-pivot determinant checked')

for d in range(9):
    for k in (3,4):
        domain=2+max(0,k-2-d)
        target=max(0,k-1-d)
        assert domain>target
    if d:
        assert max(0,2-d)<=1
# Powers one through four on at most four nonzero labels have nonzero determinant.
for us in [(Q(-1),),(Q(-3),Q(2)),(Q(-2),Q(3),Q(7)),(Q(-2),Q(1),Q(5),Q(10))]:
    det=sum((-1)**sum(p[i]>p[j] for i in range(len(us)) for j in range(i+1,len(us)))*
        prod(us[p[i]]**(i+1) for i in range(len(us)))
        for p in __import__('itertools').permutations(range(len(us))))
    assert det==prod(us)*prod(v-u for i,u in enumerate(us) for v in us[i+1:])!=0
print('signed terminal powers, charged-prefix dimensions, and early split gap checked')
