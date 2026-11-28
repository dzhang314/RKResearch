#!/usr/bin/env python3
"""Exact rational LDL witness for six polynomial-square moments."""
from math import comb
from fractions import Fraction as Q

basis = [
    [(-1)**(k-i)*comb(k,i)*comb(k+i,i) for i in range(k+1)]
    for k in range(6)
]
assert [v[-1] for v in basis] == [1,2,6,20,70,252]

def prod_int(a,b):
    return sum(Q(x*y,i+j+1) for i,x in enumerate(a) for j,y in enumerate(b))

G=[[prod_int(a,b) for b in basis] for a in basis]
assert G == [[Q(1,2*i+1) if i==j else Q(0) for j in range(6)] for i in range(6)]
print('shifted polynomial basis leading coefficients', [v[-1] for v in basis])
print('exact diagonal formal-integral pivots', list(map(str,[G[i][i] for i in range(6)])))
