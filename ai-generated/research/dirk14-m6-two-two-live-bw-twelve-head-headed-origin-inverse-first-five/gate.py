#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
import sys
direct=sys.argv[1]=="direct"
n=0
for d in ([Q(2),Q(-2),Q(0),Q(0)],[Q(1),Q(3),Q(-4),Q(0)],[Q(2),Q(-5),Q(-5),Q(8)]):
 for b,s,z in product(([Q(-1),Q(0),Q(3),Q(-2)],[Q(2),Q(-2),Q(0),Q(0)]),[Q(-4,3),Q(0),Q(9,8)],[Q(-3,5),Q(0),Q(4,7)]):
    v=[s if di else z for di in d]
    if direct:
        P=[[Q(i==j)-d[i]*Q(j==0)/d[0] for j in range(4)] for i in range(1,4)]
        beta=[sum(c*x for c,x in zip(p,b)) for p in P]
        head=[sum(c*x*y for c,x,y in zip(p,b,v)) for p in P]
    else:
        beta=[bi-b[0]*di/d[0] for bi,di in zip(b[1:],d[1:])]
        head=[bi*vi-b[0]*v[0]*di/d[0] for bi,vi,di in zip(b[1:],v[1:],d[1:])]
    assert head==[bi*vi for bi,vi in zip(beta,v[1:])]
    n+=1
assert n==54
print("54 exact signed constant-v support projections, allowing retained zero mass and larger d support.")
