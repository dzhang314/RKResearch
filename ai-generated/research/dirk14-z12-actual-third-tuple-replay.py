#!/usr/bin/env python3
from fractions import Fraction as Q
from math import gcd,lcm
from functools import reduce
L=[-1,56,-756,4200,-11550,16632,-12012,3432]
D=[1,-27,225,-825,1485,-1287,429]
A=[L[k]+(D[k] if k<7 else 0)-(D[k-1] if k else 0) for k in range(8)]

# Remainder of z^i modulo H_2=z²-6z/5+3/10, for 0<=i<=7.
powr=[(Q(1),Q(0))]
for _ in range(7):
    a,b=powr[-1]
    powr.append((-Q(3,10)*b, a+Q(6,5)*b))
r=[[Q(0)]*15 for _ in range(2)]
for i,l in enumerate(L):
    for j,a in enumerate(A):
        for k in (0,1): r[k][i+j]+=l*a*(powr[i][k]-powr[j][k])
def trim(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    return a
def prim(a):
    a=trim(a); d=lcm(*(x.denominator for x in a))
    v=[int(d*x) for x in a]; g=reduce(gcd,v)
    if v[-1]<0:g=-g
    return [x//g for x in v]
assert r[0][0]==r[1][0]==0
F=[prim(x[1:]) for x in r] # remove the exact v factor, v!=0
assert [len(x)-1 for x in F]==[12,12]
p=101
def fm(a):return trim(x%p for x in a)
def rem(a,b):
    a=fm(a)
    while a and len(a)>=len(b):
        j=len(a)-len(b); z=a[-1]*pow(b[-1],-1,p)%p
        for i,x in enumerate(b): a[i+j]=(a[i+j]-z*x)%p
        a=trim(a)
    return a
a,b=map(fm,F)
assert [len(a)-1,len(b)-1]==[12,12]
while b:a,b=b,rem(a,b)
assert len(a)==1
print("k=3 cross-root remainders degrees 12,12 after exact v removal; gcd mod101=1")
