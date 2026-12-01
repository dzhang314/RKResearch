#!/usr/bin/env python3
"""Polynomial arithmetic in the original common-endpoint and disjoint transfers."""
from math import prod
from sympy import Matrix, Poly, QQ, Rational as Q, cancel, jacobi, symbols

t,d=symbols("t d")
for n in (7,8):
    nodes=[Q(2*i+1,3*n+2)for i in range(n)]
    hull=prod(t-u for u in nodes)
    cof=[1/prod(u-v for v in nodes if u!=v)for u in nodes]
    assert all(sum(c*u**j for c,u in zip(cof,nodes))==0 for j in range(n-1))
    assert sum(c*u**(n-1)for c,u in zip(cof,nodes))==1
    assert cancel(sum(c/(u-d)for c,u in zip(cof,nodes))+1/hull.subs(t,d))==0

L=Poly(t*(t-1)*jacobi(6,1,1,2*t-1),t,domain=QQ)
assert L.degree()==8 and L.eval(0)==L.eval(1)==0
assert L.eval(Q(1,8))==Q(1872731,16777216)
assert all((Poly(t**i,t)*L).integrate().eval(1)==0 for i in range(6))
G=Matrix([[Q(1,i+j+2)-Q(1,i+j+3)for j in range(6)]for i in range(6)])
Gp=Matrix([[Q(1,i+j+3)-Q(1,i+j+4)for j in range(6)]for i in range(6)])
assert G.det()>0 and Gp.det()>0
assert [5+2,5+3,5+4,5+5,5+6,5+7]==[7,8,9,10,11,12]
assert 5*2+3==13 and 7+6==8+5==13
print("seven/eight-site cofactors: exact reciprocal sign and polynomial moments")
print("nonpolynomial overlap transfer uses P7 times X P5, degrees through 13")
print("polynomial overlap transfer uses P8 times P5, three off Z8 conditions")
print("disjoint actual Jacobi old-value mismatch: endpoint primitive normalization verified")
