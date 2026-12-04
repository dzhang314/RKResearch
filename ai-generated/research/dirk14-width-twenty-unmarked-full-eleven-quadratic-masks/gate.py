#!/usr/bin/env python3
"""Local value-class Vandermonde pivots and weighted mask head budget."""
from itertools import combinations
from math import prod
from fractions import Fraction as Q
import sys
mode=sys.argv[1]
A=(-3,-1,1,2)
if mode=="fast":
    for k in (2,3):
        for z in combinations(A,k):
            assert prod(z)*prod(z[j]-z[i] for j in range(k) for i in range(j))!=0
    budgets=[(8-k)-(3-k) for k in range(4)]
elif mode=="direct":
    import sympy as s
    for k in (2,3):
        for z in combinations(A,k):
            assert s.Matrix([[a**j for j in range(1,k+1)] for a in z]).det()!=0
    budgets=[]
    for k in range(4):
        budgets.append(min(t-r for t in range(8-k,21) for r in range(4-k)))
else:
    raise AssertionError(mode)
assert budgets==[5]*4
print("Nonzero two/three-value pure powers give genuine local class indicators.")
print("Every nonzero weighted moving coupling pays at least five off-mask head labels:",budgets)
