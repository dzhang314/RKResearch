#!/usr/bin/env python3
"""Exact split-prime closure of the fixed quiet three/four-site flags."""
from itertools import combinations, permutations
from math import comb,isqrt
p=100483
assert all(p%d for d in range(2,isqrt(p)+1))
def f(x):
    u=2*x-1
    return (x-1)*u*(715*u**6-1001*u**4+385*u*u-35)
nodes=[x for x in range(p) if f(x)%p==0]
assert nodes==[1,20663,31794,41307,50242,59177,68690,79821]
def factor(P,a):
    o=[0]*(len(P)+1)
    for i,c in enumerate(P):
        o[i]=(o[i]-a*c)%p
        o[i+1]=(o[i+1]+c)%p
    return o
def complement(H):
    M=[1]
    for x in nodes:
        if x not in H:M=factor(M,x)
    return M
def p7(x):
    # The common monic normalization cancels in the comparisons.
    return sum((-1)**(7-i)*comb(7,i)*comb(8+i,7)*pow(x,i,p) for i in range(8))%p
def I(M,a):
    return [sum(c*pow(a,i+j+1,p)*pow(i+j+1,-1,p)
                for i,c in enumerate(M))%p for j in (1,2,3)]
n=0
for H0 in combinations(nodes[1:],3):
    M=complement((1,)+H0)
    for a in H0:
        A=I(M,a)
        assert (A[0]*A[2]-A[1]**2)%p!=0,(H0,a)
        n+=1
assert n==105
print("quiet four-site geometric moment failures:",n)
n=0
for H0 in combinations(nodes[1:],2):
    M=complement((1,)+H0)
    for a,b in permutations(H0):
        A,B=I(M,a),I(M,b)
        assert A[0]!=0 and (a*p7(a))%p!=0,(H0,a,b)
        z=A[1]*pow(A[0],-1,p)%p
        lhs=(B[2]-(a+z)*B[1]+a*z*B[0])*(a*p7(a))
        rhs=b*p7(b)*(A[2]-z*A[1])
        assert (lhs-rhs)%p!=0,(H0,a,b)
        n+=1
assert n==42
print("quiet three-site compensated ninth correction failures:",n)