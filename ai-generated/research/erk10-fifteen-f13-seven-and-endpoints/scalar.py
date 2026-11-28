#!/usr/bin/env python3
"""Exact 13-residue degree-nine quadrature slots with seven high nonzero sites."""
from itertools import combinations
P=13
I=[0]+[pow(x,-1,P)for x in range(1,P)]
def monic(roots):
 a=[1]
 for x in roots:
  a=[(k-x*j)%P for k,j in zip([0]+a,a+[0])]
 return a
def moment(co,j=0):
 return sum(a*I[k+j+1]for k,a in enumerate(co))%P
def prod(xs):
 r=1
 for x in xs:r=r*x%P
 return r
def points(n=7):
 for c in combinations(range(2,P),n-1):
  s=(0,1,*c)
  nodal=monic(s)
  if any(moment(nodal,j)for j in range(9-n)):continue
  W={x:moment(monic(t for t in s if x!=t))*I[prod(x-t for t in s if x!=t)]%P for x in s}
  assert all(sum(w*x**j for x,w in W.items())%P==I[j+1]for j in range(10))
  yield W
def gammas(V):
 G={}
 for y in V:
  z=prod([1-y,*[y-t for t in V if t!=y]])
  assert z
  G[y]=I[z]
 return G
if __name__=='__main__':
 G=list(points())
 assert len(G)==9
 assert sum(all(w.values())for w in G)==3
 for i,w in enumerate(G):
  V=[x for x in w if x not in (0,1)]
  print(i,tuple(w),tuple(w.values()),tuple(gammas(V).values()))
