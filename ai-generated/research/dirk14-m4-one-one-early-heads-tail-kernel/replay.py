#!/usr/bin/env python3
"""Independent exact fixed Lobatto weight identity in the shared tail kernel."""
from fractions import Fraction
from math import comb

D=[1,-27,225,-825,1485,-1287,429]
L7=[(-1)**(7+j)*comb(7,j)*comb(7+j,j) for j in range(8)]


def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c


H=mul([0,-1,1],D)
assert [k*H[k] for k in range(1,9)]==L7
T=[sum(Fraction(H[k],k-j) for k in range(j+1,9)) for j in range(8)]
res=[56*x for x in mul(T,L7)]
res[0]-=1
quo=[Fraction(0)]*(len(res)-len(H)+1)
for i in range(len(quo)-1,-1,-1):
    quo[i]=Fraction(res[i+len(H)-1],H[-1])
    for j,x in enumerate(H):
        res[i+j]-=quo[i]*x
assert not any(res)
assert mul(quo,H)==[56*x-(i==0) for i,x in enumerate(mul(T,L7))]
assert -T[0]==sum(T)==Fraction(1,56)
# A monomial at integer exponent 1..3 plus a shift k=0..2 costs at most five.
assert max(j+k for j in (1,2,3) for k in (0,1,2))==5
print("Exact H'=L7, 56*T*L7=1 modulo the eight-site hull, both endpoint weights 1/56.")
print("All three monomial read inputs have genuine degree at most five.")
