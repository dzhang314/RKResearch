from functools import lru_cache
from math import prod
@lru_cache(None)
def trees(n):
 if n==1:return ((),)
 small=[(k,t)for k in range(1,n)for t in trees(k)]
 def sub(k,i):
  if k==0:yield ();return
  for j in range(i,len(small)):
   h,t=small[j]
   if h>k:break
   for q in sub(k-h,j):yield(t,)+q
 return tuple(sub(n-1,0))
@lru_cache(None)
def size(t):return 1+sum(size(q)for q in t)
@lru_cache(None)
def fact(t):return size(t)*prod(fact(q)for q in t)
