#!/usr/bin/env python3
from fractions import Fraction as Q
from math import prod
import sys

mode = sys.argv[1]

def mul(p,q):
    out = [Q(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j] += a*b
    return out

def ev(p,x):
    acc = Q(0)
    for a in reversed(p):
        acc = acc*x+a
    return acc

for k in range(5):
    n = 15-k
    xs = list(range(n))
    pole = Q(1,2)
    basis = [prod(a-b for b in xs if b!=a) for a in xs]
    if mode == 'fast':
        assert [sum(Q(a**m,d) for a,d in zip(xs,basis)) for m in range(n)] == [0]*(n-1)+[1]
        assert sum(1/(d*(a-pole)) for a,d in zip(xs,basis)) == -1/prod(pole-b for b in xs)
    else:
        v = [Q(1)]
        for a in xs:
            v = mul(v,[-a,1])
        total = [Q(0)]*n
        for a,d in zip(xs,basis):
            numer = [Q(1)]
            for b in xs:
                if a!=b:
                    numer = mul(numer,[-b,1])
            assert ev(numer,a)==d
            for j,r in enumerate(numer):
                total[j] += r/d
        assert total == [1]+[0]*(n-1)
        assert ev(total,pole) == -ev(v,pole)*sum(1/(d*(a-pole)) for a,d in zip(xs,basis))
        # Vandermonde interpolation fixes the top coefficient in degree n-1.
        for m in range(n):
            top = sum(Q(a**m,d) for a,d in zip(xs,basis))
            assert top == (m==n-1)
    for j in range(3,6):
        if j-1-k >= 0:
            assert 10+j-1-k+5-j == n-1
            assert 10+j-1-k-1 <= n-2
        assert k+max(0,j-1-k) == max(k,j-1)
    if 3-k>=0:
        assert 10+3-k+1==n-1 and 10+3-k-1<=n-2
print('all five no-pole ranks: exact barycentric residues and one lost signed/coupling degree')
for m in (Q(-3,7),Q(5,4)):
    for a,b in ((Q(2),Q(3)),(Q(2),Q(-5,2)),(Q(-7,3),Q(4))):
        if mode=='fast':
            u,v = m*b/(b-a),-m*a/(b-a)
            assert u+v==m and u*a+v*b==0
            assert u*a*a+v*b*b==-m*a*b
        else:
            u = -m*b/(a-b)
            v = m-u
            assert u*a+v*b==0 and (u*a*a+v*b*b)+(m*a*b)==0
        assert m*a*b!=0
for j in (3,4,5):
    assert 8+j-1<=12
assert 8+3==11
print('live-pole cyclic split: exact nonzero quadratic residual and genuine product budgets')
