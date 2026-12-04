#!/usr/bin/env python3
"""Exact stops of all fixed factors of degree at most five."""
from itertools import combinations
from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx

p=103
K=fq_default_ctx(p,4,"w")
P=fq_default_poly_ctx(K)
X=P.gen()
zero=K(0)
def grid(x):
    f=(x*(x-1))**8
    for _ in range(9):
        f=f.derivative()
    return f/f[7]
exact=grid(fmpq_poly([0,1]))
assert all(int(x.denominator)%p for x in exact)
f=grid(X)
assert f==P([K(int(x.numerator)%p)/K(int(x.denominator)%p) for x in exact])
roots=[x for x,m in f.roots() if m==1]
assert len(roots)==len(set(roots))==7 and zero not in roots and K(1) not in roots
totals=[]
for d in range(6):
    n=0
    for endpoint in range(1+min(1,d)):
        for choices in combinations(roots,d-endpoint):
            R=X**endpoint
            for c in choices:
                R*=X-c
            for a in roots:
                if a in choices:
                    continue
                value=sum((R[j]*a**(j+2)/K(j+2) for j in range(d+1)),zero)
                assert value!=zero,(d,endpoint,choices,a)
                n+=1
    totals.append(n)
assert totals==[7,49,147,245,245,147] and sum(totals)==840
print("Prime 103: positive quadrature's seven interior Lobatto labels reduce simply.")
print("Degrees zero through five: 7, 49, 147, 245, 245, 147 exact nonzero fixed stops.")
