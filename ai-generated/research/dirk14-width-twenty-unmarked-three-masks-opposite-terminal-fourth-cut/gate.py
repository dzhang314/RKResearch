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
    r,a,b = symbols(3)
    s=a+b; p=a*b
    J1=Q(1,5)*r**5-Q(1,4)*(s+r)*r**4+Q(1,3)*(p+r*s)*r**3-Q(1,2)*p*r**3
    J2=Q(1,6)*r**6-Q(1,5)*(s+r)*r**5+Q(1,4)*(p+r*s)*r**4-Q(1,3)*p*r**4
    assert J1==-Q(1,60)*r**3*(3*r**2-5*s*r+10*p)
    assert J2==-Q(1,60)*r**4*(2*r**2-3*s*r+5*p)
    assert 2*(2*r**2-3*s*r+5*p)-(3*r**2-5*s*r+10*p)==r*(r-s)
    z,=symbols(1); one=Polynomial({(0,):1})
    F1=Q(1,4)*one-Q(1,3)*(z+one)+Q(1,2)*z
    Fs=Q(1,4)*z**2-Q(1,3)*(z+one)*z+Q(1,2)*z
    G1=Q(1,5)*one; Gs=3*z**2-4*z+Q(6,5)*one
    residue=F1*Gs-Fs*G1
    q=z**2-z+Q(1,5)*one
    assert residue==-Q(1,50)*one+(Q(1,2)*z-Q(2,5)*one)*q
else:
    def mult(A,B):
        C=[Q(0)]*(len(A)+len(B)-1)
        for j,a in enumerate(A):
            for k,b in enumerate(B):
                C[j+k]+=a*b
        return C
    for a,b,r in product(map(Q,[-5,-2,1,3]),repeat=3):
        V=mult(mult([-a,1],[-b,1]),[-r,1])
        p= [0]+V
        q= [0,0]+V
        integral=lambda c: sum(t*r**(j+1)/(j+1) for j,t in enumerate(c))
        assert integral(p)==-r**3*(3*r*r-5*(a+b)*r+10*a*b)/60
        assert integral(q)==-r**4*(2*r*r-3*(a+b)*r+5*a*b)/60
    # Independent evaluation in Q[z]/(z^2-z+1/5) without a floating root.
    add=lambda A,B:(A[0]+B[0],A[1]+B[1])
    neg=lambda A:(-A[0],-A[1])
    scale=lambda q,A:(q*A[0],q*A[1])
    mul=lambda A,B:(A[0]*B[0]-Q(1,5)*A[1]*B[1],A[0]*B[1]+A[1]*B[0]+A[1]*B[1])
    c=lambda a:(Q(a),Q(0))
    Z=(Q(0),Q(1)); O=c(1)
    def F(X):
        return add(add(scale(Q(1,4),mul(X,X)),neg(scale(Q(1,3),mul(add(Z,O),X)))),scale(Q(1,2),Z))
    def G(X):
        return add(add(scale(3,mul(X,X)),scale(-4,X)),c(Q(6,5)))
    assert add(mul(F(O),G(Z)),neg(mul(F(Z),G(O))))==c(-Q(1,50))
print('scalar split integrals recover the Lobatto shape and reject a first-two split exactly')
