#!/usr/bin/env python3
"""Exact literal signed class controls, no replacement RK tableau used."""
from fractions import Fraction as Q
from itertools import product
import sys
direct=sys.argv[1]=="direct"
n=0
for p,b0,b1,v in product((Q(-3,4),Q(2,5)),(Q(-6,5),Q(2,7)),(Q(6,5),Q(-6,5),Q(4,9)),(Q(-7,6),Q(0),Q(13,4))):
    if direct:
        Qmat=((Q(1),Q(0)),(Q(-1),Q(0)))
        d=(p,-p)
        assert tuple(sum(Qmat[i][j]*d[j] for j in range(2)) for i in range(2))==d
        B=(b0,b1);V=(v*b0,v*b1)
        beta=B[1]-sum(Qmat[1][j]*B[j] for j in range(2))
        read=V[1]-sum(Qmat[1][j]*V[j] for j in range(2))
    else:
        beta=b1-b0*(-p)/p
        read=b1*v-b0*v*(-p)/p
    assert beta==b0+b1 and read==beta*v
    if b0+b1==0: assert beta==read==0
    n+=1
assert n==36
print("36 signed same-clock class controls; beta sum and proportional v read preserved even at exact zero mass.")
