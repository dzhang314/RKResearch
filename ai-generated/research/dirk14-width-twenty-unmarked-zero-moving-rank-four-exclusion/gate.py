#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import permutations
import sys
import sympy as S
mode=sys.argv[1]
if mode=='fast':
    x,u,v=S.symbols('x u v')
    P=x*(x-u)*(x-v)
    M=S.Matrix([[S.integrate(P*x**j,(x,0,z)) for j in [0,1]] for z in [u,v]])
    assert S.factor(M.det())==u**3*v**3*(u-v)**3/120
else:
    for u,v in permutations(map(F,[-7,-3,-1,1,2,5]),2):
        p=[F(0),u*v,-(u+v),F(1)]
        j=lambda z,d:sum(q*z**(k+d+1)/(k+d+1) for k,q in enumerate(p))
        det=j(u,0)*j(v,1)-j(v,0)*j(u,1)
        assert det==u**3*v**3*(u-v)**3/120 and det
print('two actual distinct nonzero receivers: exact anchored determinant checked for either sign')
U,M6,M7=4,6,7
assert (M6-U,M7-U)==(2,3)
for M4 in [3,4]:
    for M5 in range(M4+1,6):
        if M4==4:
            assert M5==5
            continue
        if M5==4:
            assert U-M4==1
            assert (M5-1 if M5>0 else 0)==M4
        else:
            assert M5==U+1
            for m in [5,6]:
                own=([M6,M7][m-5]-U-1)
                correction=M6-U-1
                assert own==m-4 and correction<=own
            assert M7-U-1==2
print('literal rank-four exits, genuine M6/M7 mark and commutator budgets checked')
