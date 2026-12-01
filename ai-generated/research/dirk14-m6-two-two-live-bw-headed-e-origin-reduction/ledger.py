#!/usr/bin/env python3
"""Exact arithmetic sanity for the headed-origin support and paid residues."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"

for t in (0,1):
    m=13-t
    H=tuple(Q(i+2,3) for i in range(m-t-1))
    T=(Q(0),)+(Q(2,7),)*t
    X=T+H
    assert len(set(X))==m
    assert len(H)==12-2*t==2*(6-t)
    mass=[]
    for x in T:
        if direct:
            h=prod(x-y for y in H)
            kprime=prod(x-y for y in X if x!=y)
            mass.append(h/kprime)
        else:
            mass.append(Q(1)/prod(x-y for y in T if x!=y))
    assert all(mass)
    M=[sum(v*x**j for v,x in zip(mass,T)) for j in range(t+1)]
    assert M==[0]*t+[1]
    print("Physical head count, exceptional support, sharp residual degree, moments",m,len(T),len(H),M)

seen=0
for u,v,b,c in product((-3,-1,2),(-2,1,4),(-2,1,3),(-1,1,2)):
    B=[Q(b*u**j+c*v**j) for j in (1,2,3)]
    lhs=B[0]*B[2]-B[1]*B[1] if direct else Q(b*c*u*v*(u-v)**2)
    assert lhs==b*c*u*v*(u-v)**2 and lhs!=0
    seen+=1
print("Strict distinct-nonzero two-class determinant checks",seen)
