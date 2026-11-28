#!/usr/bin/env python3
from itertools import combinations
p=13
def product(xs):
  o=1
  for t in xs:o=o*t%p
  return o
def poly(roots):
  a=[1]
  for r in roots:a=[(u-r*v)%p for u,v in zip([0]+a,a+[0])]
  return a
def mom(q,j):
  return sum(v*pow(i+j+1,-1,p)for i,v in enumerate(q))%p
def pools(sites):
  return {a:mom(poly(b for b in sites if b!=a),0)*pow(product(a-b for b in sites if b!=a),-1,p)%p for a in sites}
def scan():
 for d in range(5,10):
  att=[]
  for ss in combinations(range(2,p),d-1):
   s=(0,1,*ss)
   P=poly(s)
   if any(mom(P,j)for j in range(10-len(s))):continue
   W=pools(s)
   assert all(sum(a**k*b for a,b in W.items())%p==pow(k+1,-1,p)for k in range(10))
   att.append(W)
  print(d,len(att), flush=True)
  if d<=7:
   for W in att:
    print(' ',W,flush=True)
 return
if __name__=='__main__':scan()
