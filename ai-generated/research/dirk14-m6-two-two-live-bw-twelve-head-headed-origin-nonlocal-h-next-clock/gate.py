#!/usr/bin/env python3
from fractions import Fraction as Q
import sys
direct=sys.argv[1]=="direct"
n=0
for s in (Q(-2,7),Q(3,11),Q(-17,5),Q(8,3)):
 for t in (2*s,-s,3*s/2):
    A=t**3/(6*s*(t-s))
    B=t*(2*t-3*s)/(6*(t-s))
    q=s**3*A+t**3*B-t**4/4
    z=s**4*A+t**4*B-t**5/5
    if direct:
        S=t**3*(t-2*s)/12
        W=t**3*(4*t*t-5*s*t-5*s*s)/30
    else:
        L=t*t/2;M=t**3/3
        S=(t+s)*M-t*s*L-t**4/4
        W=(t*t+t*s+s*s)*M-t*s*(t+s)*L-t**5/5
    assert (q,z)==(S,W)
    if t==2*s:assert S==0 and W==4*s**5/15!=0
    n+=1
assert n==12
print("Twelve signed exact tau-repeat controls with the singular B5 nonzero guard.")
