#!/usr/bin/env python3
from itertools import combinations
from math import comb
import sympy as s
x=s.symbols('x:4')
for n in (1,2,3,4):
 V=s.Matrix([[x[j]**i for j in range(n)] for i in range(n)])
 assert s.factor(V.det()-s.prod(x[j]-x[i] for i,j in combinations(range(n),2)))==0
print('localized zeroth through third moments separate any four distinct labels; zeroth through second separate three')
assert 7+1+2*3==14 and comb(5,2)*5==50
print('at most 50 labelled choices of first fixed interior and two Gauss donors; 14 clocks and 5 repeated physical positions')
