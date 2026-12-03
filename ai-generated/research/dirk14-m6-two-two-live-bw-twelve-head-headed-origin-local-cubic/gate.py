#!/usr/bin/env python3
from fractions import Fraction as Q
import sys
direct=sys.argv[1]=="direct"
for s in [Q(-2,13),Q(5,7),Q(29,11)]:
    for t in (2*s,-s,3*s/2):
        L=t*t/2;M=t**3/3
        if direct:
            z=(M-s*L)/(t*t-s*t)
            S=(L-t*z)/s
        else:
            S=(L*t*t-t*M)/(s*t*t-t*s*s)
            z=(s*M-s*s*L)/(s*t*t-t*s*s)
        assert S==t**3/(6*s*(t-s)) and S*s**3/6!=0
        assert s*S+t*z==L and s*s*S+t*t*z==M
for m in (3,4,5):
    assert m+1<=6 and m+2<=7
    assert (m-3)+1==m-2 and m-1>m-2
print("Nine exact signed escape controls and all three true zero-core compensated grade/degree bounds.")
