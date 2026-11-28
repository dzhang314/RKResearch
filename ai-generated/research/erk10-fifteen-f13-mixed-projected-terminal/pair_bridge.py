#!/usr/bin/env python3
"""Exact necessary projected-clock solve when the dirt group has two copies."""
from scalars import *
from itertools import combinations,permutations
def ev(a,y):return sum(u*pow(y,k,p)for k,u in enumerate(a))%p
def Jj(a,y):return sum(u*pow(y,k+1,p)*I(k+1)for k,u in enumerate(a))%p
def linmul(a,z):
 b=[0]*(len(a)+1)
 for i,w in enumerate(a):
  b[i]=(b[i]-z*w)%p;b[i+1]=(b[i+1]+w)%p
 return b
def certificates(order,W,ga):
 Q=[1];out=[];seen=0
 for x in reversed(order):
  y=(1-x)%p
  if x!=1 and len(Q)<=4:
   for j in range(5-len(Q)):
    P=[0]*j+Q
    vals={z:ev(P,(1-z)%p)for z in order if z!=1}
    out.append((ga[x],vals,P[3] if len(P)==4 else 0,W[x]*Jj(P,y)%p))
  if W[x]:
   Q=linmul(Q,y)
  if len(Q)>4:break
 return out
def solve(A,k):
 j=0
 for c in range(k):
  i=next((i for i in range(j,len(A))if A[i][c]),None)
  if i is None:continue
  A[i],A[j]=A[j],A[i];u=I(A[j][c]);A[j]=[a*u%p for a in A[j]]
  for q in range(j+1,len(A)):
   d=A[q][c]
   if d:A[q]=[(a-d*b)%p for a,b in zip(A[q],A[j])]
  j+=1
 return not any(r[-1]for r in A[j:]),j
def charts():
 n=9
 for k,W in enumerate(quads(7),1):
  O=tuple(z for z in W if z not in (0,1));C=(1,)+O
  Ga={x:(x-1)*I(x*Hprime(C,x))%p for x in C}
  count=Counter()
  good=[]
  for order in permutations(O):
   D=certificates(order+(1,),W,Ga)
   assert D
   for U in combinations(O,2):
    mat=[[*(x*vs[u]%p for u in U),-x*c%p,b] for x,vs,c,b in D]
    ok,rank=solve(mat,3)
    count['all projected orders/shares']+=1
    if ok:
     count['compatible']+=1
     good.append((order,U))
  print('mesh',k,dict(count),flush=True)
  yield k,good
if __name__=='__main__':
 rows=list(charts())
 print('total',sum(len(g)for _,g in rows))
 print('first surviving',next(((k,g[:4])for k,g in rows if g),None))
