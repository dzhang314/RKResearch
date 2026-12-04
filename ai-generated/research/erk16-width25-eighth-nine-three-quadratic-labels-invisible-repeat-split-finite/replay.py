#!/usr/bin/env python3
"""Exact quadratic degree check for the third live site in a split ghost interval."""
from itertools import permutations
from math import factorial
from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx

prime=103
F=fq_default_ctx(prime,4,"w")
pol=P=fq_default_poly_ctx(F)
X=P.gen()
zero=F(0)
def legendre8(x):
    y=(x*(x-1))**8
    for _ in range(8):
        y=y.derivative()
    return y/factorial(8)
exact=legendre8(fmpq_poly([0,1]))
L=legendre8(X)
assert all(int(co.denominator)%prime for co in exact)
assert L==pol([F(int(co.numerator)%prime)/F(int(co.denominator)%prime) for co in exact])
fixed=[a for a,m in L.derivative().roots() if m==1]
assert len(fixed)==len(set(fixed))==7 and F(0) not in fixed and F(1) not in fixed
assert all(L(x)!=zero for x in fixed)

signed=[]
for q in permutations(range(5)):
    parity=sum(q[i]>q[j] for i in range(5) for j in range(i+1,5))
    signed.append((-1 if parity%2 else 1,q))
def det(rows):
    ans=P(0)
    for sign,q in signed:
        term=P(sign)
        for j in range(5):
            term*=rows[j][q[j]]
        ans+=term
    return ans

n=0
for a,b,c in permutations(fixed,3):
    s=b/a
    u=c/a
    rb=b*L(b)/(a*L(a))
    rc=c*L(c)/(a*L(a))
    # Use t=eta/a. Rows have already been reduced to fixed forms minus
    # multiples of the same A1. A single common rank-one perturbation
    # means the determinant has degree at most two in characteristic zero.
    t=X
    A1=[F(1)/F(k+2) for k in range(5)]
    m=[
        [F(1)/F(k+3)-t*A1[k] for k in range(5)],
        [F(1)/F(k+4)-t*t*A1[k] for k in range(5)],
        [s**(k+3)/F(k+3)-s**(k+2)/F(k+2)-rb*(t-1)*A1[k] for k in range(5)],
        [s**(k+4)/F(k+4)-s**(k+3)/F(k+3)-rb*t*(t-1)*A1[k] for k in range(5)],
        [u**(k+4)/F(k+4)-(1+s)*u**(k+3)/F(k+3)+s*u**(k+2)/F(k+2)
             -rc*(t-1)*(t-s)*A1[k] for k in range(5)],
    ]
    d=det(m)
    assert d.degree()==2 and d[2]!=zero, (a,b,c,d)
    n+=1
assert n==210
print("Each of 210 ordered distinct proper triples: third-live determinant has exact degree two mod 103.")
print("Thus at most 420 algebraic repeated-clock candidates across the triples.")
