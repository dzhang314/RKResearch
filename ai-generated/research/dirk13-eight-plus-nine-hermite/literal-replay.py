#!/usr/bin/env python3
"""Independent minimum-child rooted catalog; read only A,b,c and the degree-eight field modulus."""
from flint import fmpq as Q,fmpq_poly as P
import sys,json
from functools import cache
from math import prod
d=json.load(open(sys.argv[1]));M=P(list(map(Q,d['field'])));k=lambda a:P(list(map(Q,a)))
A=[[k(v)for v in row]for row in d['A']];b=[k(v)for v in d['b']];c=list(map(k,d['c']));I=P([1]);O=P()
assert len(A)==17 and all(len(row)==17 for row in A) and [sum(row,O)for row in A]==c
assert A[0][0]==0 and A[1][1]==Q(1,8) and all(not row[j]for i,row in enumerate(A)for j in range(i+1,17))
@cache
def forests(n,lo=1):
 if n==0:return ((),)
 R=[]
 for s in range(lo,n+1):
  for t in trees(s):
   for u in forests(n-s,s):
    if not u or t<=u[0] or grade(u[0])>s:R.append((t,*u))
 return tuple(R)
@cache
def trees(n):return forests(n-1)
@cache
def grade(t):return 1+sum(grade(a)for a in t)
@cache
def gamma(t):return grade(t)*prod(gamma(a)for a in t)
@cache
def tap(t):
 v=phi(t);return tuple(sum((a*x for a,x in zip(row,v)),O)%M for row in A)
@cache
def phi(t):
 v=[I]*17
 for c in t:v=[(q*z)%M for q,z in zip(v,tap(c))]
 return tuple(v)
for n,p in enumerate([1,1,2,4,9,20,48,115,286,719,1842,4766,12486],1):
 T=trees(n);assert len(T)==p and len(set(T))==p
 fail=sum((gamma(t)*sum((w*q for w,q in zip(b,phi(t))),O)-1)%M!=0 for t in T)
 print(n,p,p-fail,fail)
