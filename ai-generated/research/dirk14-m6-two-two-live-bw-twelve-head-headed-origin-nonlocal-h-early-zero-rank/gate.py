#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import permutations
import sys
direct=sys.argv[1]=="direct"
ss=[Q(-19,7),Q(-1,13),Q(7,9),Q(11,3),Q(19,23)]
def int_at(cs,z,shift):
    return sum(c*z**(i+1+shift)/(i+1+shift) for i,c in enumerate(cs))
n=0
for A,B in permutations(ss,2):
    if direct:
        ps=(Q(0),A*B,-(A+B),Q(1))
        a,b=int_at(ps,A,0),int_at(ps,B,0)
        c,d=int_at(ps,A,1),int_at(ps,B,1)
    else:
        a=A**3*(2*B-A)/12;b=B**3*(2*A-B)/12
        c=A**4*(5*B-3*A)/60;d=B**4*(5*A-3*B)/60
    assert a*d-b*c==A**3*B**3*(A-B)**3/120!=0
    n+=1
assert n==20
print("20 exact signed anchored-primitive two-read determinants, all nonzero without dividing a primitive.")
