#!/usr/bin/env python3
"""Small exact degree and local cancellation checks."""
from fractions import Fraction as F
for j in (2,3):
    for p in range(4-j):
        for ndbl in range(j):
            m=14-ndbl
            assert max(p+m-9,6-j+m-12)<m-(j-1)
            if ndbl and p==1:
                assert (j,m)==(2,13)
                assert m-12-p==0
                assert (1+2*(6-j)-1)+1<m-1
                assert 1+2*(6-j)<m-1
            if p==0:
                assert (1+2*(6-j))+1<=10
        for absent in range(j):
            M=14+(6-j)+absent
            assert M-15<=4
            leading_budget=1+(2-p)+2*p+absent
            assert leading_budget<=5<14-(j-1)
for q1,q2 in [(F(7),F(11)),(F(-2),F(5)),(F(1),F(-3))]:
    s,t=F(-13,2),F(1,5)
    q=q1+q2
    r=(q1*s+q2*t)/q
    assert q1*s*s+q2*t*t-q*r*r==q1*q2*(s-t)**2/q != 0
print("extra common-root degree ledger and literal signed two-amplitude variance")
