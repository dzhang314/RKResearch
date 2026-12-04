#!/usr/bin/env python3
"""Exact fixed stopped left/right primitive checks."""
from math import isqrt
from itertools import combinations,permutations
p=100483;nodes=[1,20663,31794,41307,50242,59177,68690,79821]
assert all(p%d for d in range(2,isqrt(p)+1))
def f(x):
 u=2*x-1
 return (x-1)*u*(715*u**6-1001*u**4+385*u*u-35)
assert [x for x in range(p) if f(x)%p==0]==nodes
def factor(P,a):
 o=[0]*(len(P)+1)
 for j,c in enumerate(P): o[j]=(o[j]-a*c)%p;o[j+1]=(o[j+1]+c)%p
 return o
def comp(H):
 P=[1]
 for a in nodes:
  if a not in H:P=factor(P,a)
 return P
def right(P,b,j):
 return sum(c*((1-pow(b,i+j+1,p))*pow(i+j+1,-1,p)-(1-pow(b,i+j+2,p))*pow(i+j+2,-1,p)) for i,c in enumerate(P))%p
def left(P,a,j):
 return sum(c*pow(a,i+j+2,p)*pow(i+j+2,-1,p) for i,c in enumerate(P))%p
for l in (3,4):
 counts=[0,0,0];bads=[]
 for h in combinations(nodes,l):
  if 1 not in h:continue
  m=comp(h); H=[a for a in h if a!=1]
  for b in H:
   for j in (0,1):
    rr=right(m,b,j)
    if rr==0:bads.append((h,b,'r',j))
    counts[j]+=1
  for a,b in permutations(H,2):
   if (left(m,a,0)*right(m,b,1)-left(m,a,1)*right(m,b,0))%p==0:
    bads.append((h,a,b,'det'))
   counts[2]+=1
 assert not bads
 assert counts==([42,42,42] if l==3 else [105,105,210])
 print(f"l={l}: right M, right XM, and two-port determinants {counts}")