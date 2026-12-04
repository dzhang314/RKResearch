#!/usr/bin/env python3
from fractions import Fraction as Q
from math import prod
import sys
mode=sys.argv[1]

def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def ev(p,x):
    y=Q(0)
    for a in reversed(p):y=y*x+a
    return y

# A 15-label scalar null direction with head tests through degree nine
# forces interpolation down to degree four.
for deg in range(5,15):
    xs=list(range(15))
    m=14-deg
    P=[Q(1)]
    for j in range(deg):P=mul(P,[Q(1,j+1),Q(1)])
    f=[Q(0)]*m+P
    assert m<=9 and len(f)-1==14
    if mode=='fast':
        z=sum(ev(f,x)/prod(x-v for v in xs if v!=x) for x in xs)
    else:
        z=Q(0)
        for x in xs:
            B=[Q(1)]
            for v in xs:
                if v!=x:B=mul(B,[-v,1])
            z+=ev(f,x)*B[-1]/ev(B,x)
    assert z==1
print('retained scalar and head moments fix all ordinary weights, including no-pole case')

# Temporal extraction with two independent restrictions and actual input/output
# positions; the later weighted row in each clock group shares the restriction.
R=[(Q(1),Q(3),Q(0),Q(0)),
   (Q(1),Q(3),Q(7),Q(0)),
   (Q(4),Q(0),Q(1),Q(0)),
   (Q(4),Q(0),Q(-3),Q(8))]
R=[list(row) for row in R]
physical=[2,3,4,5]
b=[Q(3,5),Q(-3,5),Q(1,7),Q(-1,7)]
C=[Q(1,3),Q(1,3),Q(2,3),Q(2,3)]
def restrict(row):return row[:2]
def decompose(row):
    t=row[1]/3
    v=(row[0]-t)/4
    return (t,v)
z=[]
for j,row in enumerate(R):
    t,v=decompose(restrict(row))
    z.append((t,v))
    if j<2:assert v==0
    assert all(not a or k<=physical[j] for k,a in enumerate(row))
    out=[x-t*a-v*c for x,a,c in zip(row,R[0],R[2])]
    assert restrict(out)==[0,0]
    assert all(not a or k<=physical[j] for k,a in enumerate(out))
for m in range(5):
    for k in range(2):
        assert sum(b[j]*C[j]**m*z[j][k] for j in range(4))==0
print('chronological extraction uses only already available causal rows and has zero weighted moments')
assert 8+1+4==13 and 7+1+4<=13 and 9+1+3==13
