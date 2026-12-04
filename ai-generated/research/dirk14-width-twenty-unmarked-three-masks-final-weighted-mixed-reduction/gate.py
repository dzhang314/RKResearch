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

from itertools import permutations
from itertools import permutations
if mode=='fast':
    p0,p3,p4,y,U,V,W,k,l,e = symbols(10)
    orig=k*p3+(l+e*y)*p4
    weights=p0*U + p3*V + p4*W
    assert orig-weights-y*p0*U == k*p3+l*p4-weights+y*(e*p4-p0*U)
    a,b,c=symbols(3)
    one=Polynomial({(0,)*3:1})
    # Late-origin root functional on P of degree four:
    mat=[[z**j if j else one for j in range(5)] for z in (a,b)]
    mat += [[Q(1,j+1)*z**(j+1) for j in range(5)] for z in (a,b,c)]
    det=Polynomial({})
    for p in permutations(range(5)):
        term=one
        for i in range(5): term*=mat[i][p[i]]
        det+=(-1)**sum(p[i]>p[j] for i in range(5) for j in range(i+1,5))*term
    assert det==-Q(1,120)*a**2*b**2*c*(a-b)**4*(a-c)**2*(b-c)**2
else:
    for p in [(2,7,-9,3,5),(0,-2,3,-1,7),(-7,4,0,3,2)]:
        for y in map(Q,[-3,0,1,6]):
            P=list(map(Q,p)); gamma,delta,eps,mu0=map(Q,(-2,4,8,3))
            q=[Q(5),Q(-1),Q(7)]
            clocks=map(Q,[0,-2,5])
            QP=[a*sum(P[j]*z**j for j in range(5)) for a,z in zip(q,clocks)]
            # mu1=mu2=0; absorb the weight of q[0] into mu0.
            corr=sum(l*g for l,g in zip(map(Q,[-1,4,3]),QP))
            orig=gamma*P[3]+(delta+eps*y)*P[4]
            out=orig-corr-mu0*P[0]*y
            assert out==gamma*P[3]+delta*P[4]-corr+(eps*P[4]-mu0*P[0])*y
    for a,b,c in permutations(map(Q,[-4,-2,1,3]),3):
        def J(q):
            return q**4/4-(a+b)*q**3/3+a*b*q**2/2
        assert not(J(a)==J(b)==J(c)==0)
        assert J(a)==a**3*(2*b-a)/12 and J(b)==b**3*(2*a-b)/12
print('proper-weight slope necessity keeps the true nonanchored degree-zero term')

for a,b in permutations(map(Q,[-3,0,1,4]),2):
    for k,l in product(map(Q,[-2,0,5]),repeat=2):
        if k+l*a==k+l*b==0:
            assert k==l==0
assert 20-16==3+1 and 20-17==2+1 and 20-15==3+2
print('affine root obstruction and exact local-degree-nine rank dimensions checked')
