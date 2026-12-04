#!/usr/bin/env python3
"""Exact split-prime first/second causal tests for eight fixed nonzero nodes."""
from itertools import combinations, permutations
from math import isqrt

p = 100483
assert all(p%d for d in range(2,isqrt(p)+1))
def lobatto(x):
    u = 2*x-1
    return x*(x-1)*u*(715*u**6-1001*u**4+385*u*u-35)
nodes = [x for x in range(1,p) if lobatto(x)%p==0]
assert nodes == [1,20663,31794,41307,50242,59177,68690,79821]

def factor(poly,r):
    out = [0]*(len(poly)+1)
    for i,v in enumerate(poly):
        out[i] = (out[i]-r*v)%p
        out[i+1] = (out[i+1]+v)%p
    return out

def complement(h):
    M=[1]
    for xi in nodes:
        if xi not in h: M=factor(M,xi)
    return M

def primitive(poly,a,j):
    return sum(v*pow(a,i+j+2,p)*pow(i+j+2,-1,p)
               for i,v in enumerate(poly))%p

counts=[]
for l in range(3,9):
    n=0
    for h in combinations(nodes,l):
        M=complement(h)
        for a in h:
            assert primitive(M,a,0)!=0,(h,a)
            n+=1
    counts.append(n)
assert counts==[168,280,280,168,56,8]
print("fixed first primitives, l=3,...,8:",counts)

n=0
for h in combinations(nodes,5):
    M=complement(h)
    for a,b in permutations(h,2):
        J=factor(M,a)
        matrix_det=(primitive(J,a,0)*primitive(J,b,1)
                    -primitive(J,a,1)*primitive(J,b,0))%p
        assert matrix_det!=0,(h,a,b)
        n+=1
assert n==1120
print("fixed two-stage causal determinants:",n)