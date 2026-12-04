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
if mode == 'fast':
    a,b,c=symbols(3)
    one=Polynomial({(0,)*3:1})
    def row(z):
        return [one]+[z**j for j in range(1,5)]
    def primitive_row(z):
        return [Q(1,j+1)*z**(j+1) for j in range(5)]
    matrix=[row(a),row(b)]+list(map(primitive_row,(a,b,c)))
    det=Polynomial({})
    for p in permutations(range(5)):
        term=one
        for i in range(5): term*=matrix[i][p[i]]
        det+=(-1)**sum(p[i]>p[j] for i in range(5) for j in range(i+1,5))*term
    assert det==-Q(1,120)*a**2*b**2*c*(a-b)**4*(a-c)**2*(b-c)**2
else:
    def det(A):
        A=[row[:] for row in A]
        prod=Q(1)
        for i in range(len(A)):
            j=next(j for j in range(i,len(A)) if A[j][i])
            if j!=i:
                A[j],A[i]=A[i],A[j]
                prod=-prod
            p=A[i][i]; prod*=p
            for k in range(i+1,len(A)):
                r=A[k][i]/p
                A[k]=[x-r*y for x,y in zip(A[k],A[i])]
        return prod
    for a,b,c in permutations(map(Q,[-5,-2,-1,1,2,5]),3):
        M=[[z**j for j in range(5)] for z in (a,b)]+[[z**(j+1)/(j+1) for j in range(5)] for z in (a,b,c)]
        assert det(M)==-a*a*b*b*c*(a-b)**4*(a-c)**2*(b-c)**2/120!=0
    # Check the cancellation across the two actual pivot coordinates without
    # presupposing that the terminal and first proper clocks are adjacent.
    for b_s,d,eps,c,u,a,p1,p2,p3,p4,g,delta,y in [
        map(Q,(3,2,-7,8,-3,2,5,6,9,4,-1,-2,2)),
        map(Q,(-1,4,3,1,8,4,-1,0,1,3,6,-8,-5)) ]:
        p0=eps*p4/(b_s*d)
        coeffs=(p0,p1,p2,p3,p4)
        pu=sum(value*u**k for k,value in enumerate(coeffs))
        orig = g*p3 + (delta+eps*y)*p4
        pivot_cut = b_s*p0*(c+d*y) + a*pu
        assert orig-pivot_cut==g*p3+delta*p4-b_s*c*p0-a*pu
print('constant-mode calibration and signed confluent polynomial determinant checked')
for raw_before,returned,other in product(range(3,10),[False,True],[False,True]):
    # returned means the literal u mate had returned with nonzero merged pool;
    # other means a weighted alternate head at u was present.
    proj_before=raw_before-1+int(returned or other)
    if proj_before<3:
        assert raw_before==3 and not returned and not other
        assert not (returned or other)  # the verified before-fourth cut needs this disjunction
print('the two causal deletions can remove at most one leading proper label before the terminal partner')
