#!/usr/bin/env python3
from fractions import Fraction as Q

L=[-1,56,-756,4200,-11550,16632,-12012,3432]
D=[1,-27,225,-825,1485,-1287,429]
A=[L[i]+(D[i] if i<len(D) else 0)-(D[i-1] if i else 0) for i in range(len(L))]
def ev(f,u):
    h=0
    for c in f[::-1]: h=h*u+c
    return h
l,r=Q(1671996,10**7),Q(1671997,10**7)
def C(u): return ev(L,u)*ev(A,2*u)-ev(L,2*u)*ev(A,u)
assert C(l)<0<C(r)
def mul(x,y):
    z=[v*w for v in x for w in y]
    return min(z),max(z)
def horner(fig,a,b):
    lo=hi=Q(0)
    for c in fig[::-1]:
        lo,hi=mul((lo,hi),(a,b))
        lo+=c; hi+=c
    return lo,hi
p=horner(L,l,r); q=horner(A,l,r); qq=horner(A,2*l,2*r)
assert q[1] < p[0] <= p[1] < 0 and qq[0]>0
print("exact sign change; A(u)<L7(u)<0<A(2u); scalar exception with 0<σ<1")
