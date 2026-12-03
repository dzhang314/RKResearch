#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
import sys
direct=sys.argv[1]=='direct'
def mv(M,v):return [sum(a*b for a,b in zip(row,v)) for row in M]
n=0
for y,z,u,A,B,s in product(map(Q,(-3,2)),map(Q,(-3,0,2,5)),
                            map(Q,(-7,1,6)),map(Q,(-5,4)),
                            map(Q,(-8,3)),map(Q,(-6,7))):
    F=Q(0) if y!=z else Q(11,7)
    D=z-y
    h=(u-y)*B/A
    V=[s,F,Q(17,5)]
    if direct:
        T=[[Q(0),Q(0),Q(0)],[A,D,Q(0)],[B,h,Q(0)]]
        w=mv(T,V)
        zw=[a*b for a,b in zip((y,z,u),w)]
        tz=mv(T,[a*b for a,b in zip((y,z,u),V)])
        ww=mv(T,w)
        c=[a-b-k for a,b,k in zip(zw,tz,ww)]
    else:
        w=[Q(0),A*s+D*F,B*s+h*F]
        c=[Q(0),(z-y)*A*s-D*w[1],(u-y)*B*s+(u-z)*h*F-h*w[1]]
    assert D*F==0 and w[1]!=0 and c[1]==0
    if F==0: assert w[2]!=0 and c[2]==0 and h!=0
    n+=1
print(f'{n} exact signed triangular third-commutator controls and two strict-tap reads.')
