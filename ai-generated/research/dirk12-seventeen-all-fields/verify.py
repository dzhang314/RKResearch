"""Two independent rooted catalogues, modular raw order equations."""
from functools import cache
from itertools import combinations_with_replacement, product
from math import prod
from sys import argv
import json
J=json.load(open(argv[1])); p=J['characteristic']; A=J['A']; w=J['b']; n=len(A)
assert n==17 and [sum(r)%p for r in A]==J['c'] and not any(v for i,r in enumerate(A)for j,v in enumerate(r)if j>i)
@cache
def order(t):return 1+sum(order(s)for s in t)
@cache
def seq(n):
 if not n:return ((),)
 return tuple((s,*r)for k in range(1,n+1)for s in ts(k)for r in seq(n-k)if not r or (k,s)<=(order(r[0]),r[0]))
@cache
def ts(n):return seq(n-1)
@cache
def partitions(n,lo=1):
 if n==0:return ((),)
 return tuple((j,*r)for j in range(lo,n+1)for r in partitions(n-j,j))
@cache
def pt(n):
 if n==1:return ((),)
 out=[]
 for ks in partitions(n-1):
  us=[combinations_with_replacement(pt(i),ks.count(i)) for i in sorted(set(ks))]
  out.extend(tuple(t for row in group for t in row) for group in product(*us))
 return tuple(out)
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))%p
@cache
def act(t):return tuple(dot(row,phi(t))for row in A)
@cache
def phi(t):return tuple(prod(v[i]for v in map(act,t))%p for i in range(n))
@cache
def density(t):return order(t)*prod(density(s)for s in t)
count=0
for k,N in enumerate((1,1,2,4,9,20,48,115,286,719,1842,4766),1):
 t=ts(k);u=pt(k);assert len(t)==len(u)==len(set(t))==len(set(u))==N and set(t)==set(u)
 for roots in (t,u):
  for s in roots:assert density(s)*dot(w,phi(s))%p==1,(k,s)
 count+=N
bush=((),)*12
next=(density(bush)*dot(w,phi(bush))-1)%p
assert next
print('both tree catalogues agree and check',count,'literal modular equalities; next bush defect',next)
