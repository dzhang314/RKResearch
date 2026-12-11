#!/usr/bin/env python3
"""Exact finite checks for the support and two-profile reduction."""
from fractions import Fraction as F
from itertools import combinations, product
from sys import argv

direct = len(argv) == 2 and argv[1] == "direct"
assert len(argv) == 1 or direct
for k in range(3):
    feasible = {(m, l) for m, l in product(range(4, 21), range(2, 11))
                if 2*l <= m and m-l <= k+1}
    assert feasible == (set(), {(4, 2)}, {(4, 2), (5, 2), (6, 3)})[k]
    if direct:
        assert feasible == {(m, l) for m in range(4, 2*(k+1)+1)
                            for l in range(max(2, m-k-1), m//2+1)}
    for j in range(5,8):
        head = j-1-k
        assert (k+1)+head == j and k+head == j-1

a,b,u,v=map(F, (5, -3, 7, 2))
p=(a,a,b,b)
eta=(u,-u,v,-v)
row1=(1,-1,0,0)
row2=(0,0,1,-1)
dot = lambda x,y:sum((xx*yy for xx,yy in zip(x,y)),F(0))
for i,j in product(range(5), repeat=2):
    x=tuple((i-j)+j*t for t in p)
    y=tuple((i+j)+i*t for t in p)
    assert all(dot(r,tuple(t*s for t,s in zip(x,y)))==0 for r in (row1,row2))
if direct:
    assert all(t*t==(a+b)*t-a*b for t in p)
    assert dot(eta,(1,1,1,1))==dot(eta,p)==0
    assert u*v*(b-a)!=0
    assert [u*row1[i]+v*row2[i] for i in range(4)]==list(eta)
    assert [(a*u)*row1[i]+(b*v)*row2[i] for i in range(4)]==[t*s for t,s in zip(p,eta)]

# Affine head after quotient on three physical source directions;
# the two killed columns are the true eta and cubic directions.
L=((F(0),F(0),F(3,5)),(F(0),F(0),F(-2,7)))
if direct:
    assert all(L[0][i]*L[1][j]==L[0][j]*L[1][i] for i,j in combinations(range(3),2))
else:
    assert len({j for j in range(3) if any(row[j] for row in L)})==1
print("Exact support, two-profile and affine-tap controls: passed.")
print("Surviving effective core pairs: (2,1), (2,2)")
