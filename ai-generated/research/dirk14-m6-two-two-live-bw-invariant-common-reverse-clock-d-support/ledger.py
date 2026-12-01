#!/usr/bin/env python3
"""Finite pattern and exact barycentric controls; mathematical proof in README."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod
from sys import argv

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"

def rank(rows):
    a=[list(map(Q,r)) for r in rows]
    out=0
    for j in range(len(a[0])):
        k=next((k for k in range(out,len(a)) if a[k][j]), None)
        if k is None: continue
        a[out],a[k]=a[k],a[out]
        for k in range(out+1,len(a)):
            a[k]=[x*a[out][j]-y*a[k][j] for x,y in zip(a[k],a[out])]
        out+=1
    return out

counts=[]
for n in range(2,5):
    counter=Counter()
    for z in product(range(4),repeat=n):
        size=len(set(z))
        if size<=1:
            continue
        if direct:
            a=[[x**j for x in z] for j in range(3)]
            r=rank(a)
            live=all(rank([v[:k]+v[k+1:] for v in a])==r for k in range(n))
        else:
            live=size==4 or all(z.count(x)>=2 for x in set(z))
        if live:
            counter[size]+=1
    counts.append(sorted(counter.items()))
assert counts==[[],[],[(2,36),(4,24)]]
print("Full-live nonconstant trace support patterns on raw counts 2/3/4",counts)

def solve(a,b):
    a=[list(map(Q,row))+[Q(y)] for row,y in zip(a,b)]
    n=len(a)
    for j in range(n):
        i=next(i for i in range(j,n) if a[i][j])
        a[j],a[i]=a[i],a[j]
        den=a[j][j]
        a[j]=[x/den for x in a[j]]
        for i in range(n):
            if i==j: continue
            u=a[i][j]
            a[i]=[x-u*y for x,y in zip(a[i],a[j])]
    return [r[-1] for r in a]

c=0
for u in permutations(map(Q,(-5,-2,1,3,4)),4):
    if direct:
        d=solve([[x**j for x in u] for j in range(4)],(0,0,0,1))
    else:
        d=[Q(1)/prod(x-y for y in u if x!=y) for x in u]
    assert all(d)
    assert [sum(a*x**j for a,x in zip(d,u)) for j in range(4)]==[0,0,0,1]
    assert sum(a/x for a,x in zip(d,u))==-Q(1)/prod(-x for x in u)
    # Constant-u active case would make the full local trace Gram zero.
    assert all(sum(a*x**i*x**j for a,x in zip(d,u))==0
               for i in (0,1) for j in (0,1))
    c+=1
print("Four-distinct barycentric, signed division and local null-Gram identities",c)
