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

if mode=='fast':
    B,T,k,w,P,C,A,c,d,X,Q = symbols(11)
    shifted=B-T*k
    assert (B*w)-(T*w)*k == w*shifted
    # Same-clock projection on the two actual leading coordinates has the
    # exact defect slope even if either local covector has larger support.
    assert (C+A*X)*P-T*(c+d*X)*Q == C*P-T*c*Q+(A*P-T*d*Q)*X
else:
    mm=lambda A,B:[[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
    m=8
    Y=[0,3,4,0,3,0,3,6]
    t=[Q(2) if i==0 else Q(-1) if i in (3,5) else Q(0) for i in range(m)]
    u=[Q(-2) if i==1 else Q(3) if i==4 else Q(-1) if i==6 else Q(0) for i in range(m)]
    b=[Q(x) for x in (6,-4,3,-3,6,2,-2,13)]
    retained=list(range(2,m))
    pi=[[Q(i==j)-Q(j==0)*t[i]/t[0]-Q(j==1)*u[i]/u[1] for j in range(m)] for i in retained]
    E=[[Q(i==j) for j in retained] for i in range(m)]
    F=[[Q(Y[i] if i==j else 0) for j in range(m)] for i in range(m)]
    X=[[Q(Y[i] if i==j else 0) for j in retained] for i in retained]
    assert mm(pi,F)==mm(X,pi)
    v=[a[0] for a in mm(pi,[[bj] for bj in b])]
    assert sum(v)==sum(b)
    w=Q(-7,3)
    heads=[w if y==0 else Q(y*y-2*y+1) for y in Y]
    alphas=[b[i]*heads[i] for i in range(m)]
    h=[a[0] for a in mm(pi,[[bj] for bj in alphas])]
    for i in [3,5]:
        pos=retained.index(i)
        assert v[pos]==b[i]-b[0]*t[i]/t[0]
        assert h[pos]==w*v[pos]
    for i in (4,6):
        assert v[retained.index(i)]==b[i]-b[1]*u[i]/u[1]
    N=[[Q(i*i+j+1,7) if i>=j and i else Q(0) for j in range(m)] for i in range(m)]
    B=mm(mm(pi,N),E)
    assert all(B[i][j]==0 for i in range(len(retained)) for j in range(i+1,len(retained)))
print('two actual clock-local lines, possibly on more than two rows, give the same shifted weights and causal projection')

possibles=[]
for e8 in range(14,21):
    for K4,K5 in product(range(1,5),repeat=2):
        if e8>=16 and 2<=K4<=K5 and K5+2<=20-e8:
            possibles.append((e8,K4,K5))
assert possibles==[(16,2,2)]
for n in range(3,10):
    for mismatch in (False,True):
        projected=n-1+int(mismatch)
        if projected<3:
            assert n==3 and not mismatch
print('rank equality and actual mismatch/retained-label count checked')
