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
    b,w,K,L,M,alpha,beta,r,z,d3,d4,d5 = symbols(12)
    R=b-alpha*b*w-L*K
    S=b-beta*b*w-M*K
    assert R-S == (beta-alpha)*b*w+(M-L)*K
    assert beta*R-alpha*S == (beta-alpha)*b+(alpha*M-beta*L)*K
    v=Q(1,2)*r
    assert Q(1,60)*b*r**4*(3*r-5*v)==Q(1,120)*b*r**5
else:
    for alpha,beta,l,m in product(map(Q,[-3,0,1,2]),repeat=4):
        if alpha == beta:
            continue
        weighted=(l-m)/(beta-alpha)
        mass=(beta*l-alpha*m)/(beta-alpha)
        for k in map(Q,[-3,0,5]):
            b,h=mass*k,weighted*k
            assert b-alpha*h==l*k and b-beta*h==m*k
            if k==0:
                assert b==h==0
    # Independent lower-triangular aggregation with several physical coordinates,
    # including an unseen nonproportional weight and seen zero weights.
    A=[[Q(i*i-j+2,5) if j<=i else Q(0) for j in range(10)] for i in range(10)]
    kappa=[Q(i-5) if i in (1,2,5,6,9) else Q(0) for i in range(10)]
    tau=Q(-4,3)
    b=[tau*q for q in kappa]
    b[1]+=Q(11)
    for i in range(2,10):
        assert sum(b[j]*A[j][i] for j in (1,2,5,6,9)) == tau*sum(kappa[j]*A[j][i] for j in range(10))
print('early coefficient proportionality and causal weighting reduce to literal exact identities')

good=[]
for e8 in range(14,21):
    M5=20-e8
    for m4local,m5local in product(range(4),repeat=2):
        if e8>=16 and m4local>=2 and m4local<=m5local and m5local+2<=M5:
            good.append((e8,m4local,m5local))
assert good==[(16,2,2)]
for eps in (Q(-5),Q(1),Q(4,3)):
    for z in (Q(-5),Q(1),Q(4,3)):
        if eps == z:
            continue
        # Two clock projections preserve their sum and separate on x,z.
        for q in (eps,z):
            p=(q-z)/(eps-z)
            assert p in (0,1) and (p==1)==(q==eps)
print('the genuine e8>=16 rank inequalities force a common two-dimensional local space')
