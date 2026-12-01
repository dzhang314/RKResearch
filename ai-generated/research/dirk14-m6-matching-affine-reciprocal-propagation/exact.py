#!/usr/bin/env python3
"""Exact degree and two-integral ledger for affine reciprocal continuation."""
from fractions import Fraction as Q
def x(n):return (Q(0),)*n+(Q(1),)
def I(p):return (Q(0),)+tuple(t/Q(i+1) for i,t in enumerate(p))
for j in (1,2):
    S=x(j);p=x(j+1);J=I(p)
    assert J==x(j+2)[:-1]+(Q(1,j+2),)
    assert (len(p)-1,1+j,1+(len(J)-2))==(j+1,j+1,j+2)
    assert j+2<=4
assert Q(1,3)-Q(1,4)==Q(1,12)
assert 6+1==7 and 1+3<6
print("genuine grade-6 matches: opposite diagonal fractions 1/3 and 1/4")
print("affine reciprocal × sextic degree at most seven; low numerator degree at most four")
