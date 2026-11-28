#!/usr/bin/env python3
"""Exact uncollapsed coefficients for the pure/leaking D2 nine-label lanes."""
from scalars import *
from itertools import product, permutations
from pathlib import Path
import json
def kernel(A):
 r,B=mat(A);n=len(A[0]);piv=[next(i for i,v in enumerate(row)if v)for row in B[:r]]
 L=[]
 for j in range(n):
  if j in piv:continue
  col=[0]*n;col[j]=1
  for i,row in zip(piv,B):col[i]=-row[j]%p
  assert not any(D(aa,col)for aa in A)
  L.append(col)
 return L
def projective(rows):
 for k in range(len(rows)):
  for w in product(F,repeat=len(rows)-k-1):
   coeff=(*[0]*k,1,*w)
   yield tuple(sum(a*b for a,b in zip(coeff,L))%p for L in zip(*rows))
def dir_cut(W,C,Q):
 A=[[W[x]*pow(x,k,p)%p for x in C]for k in range(6)]
 B=[[Q[x]*pow(x,k,p)%p for x in C]for k in range(3)]
 Kl=kernel(A+B)
 return len(Kl), next((v for v in projective(Kl)
       if all(sum(W[x]*pow(x,k,p)*s*s for x,s in zip(C,v))%p==0 for k in (0,1))),None)
def tails(W,C,Q):
 Sc=[x for x in C if x!=1 and W[x]]
 assert len(Sc)>=3
 L=[]
 for z,x,t in permutations(Sc,3):
  if not Q[z]:continue  # last positive column at k=1
  if not Q[x]:continue  # otherwise requires both 2y/3 and 3y/4 equal later y_z
  b,c,d=[(1-v)%p for v in (z,x,t)]
  R=W[z]*I(Q[z])%p
  def f(v,k):
   y=(1-v)%p
   return ((W[v]*pow(y,k+1,p)-Q[v]*R*pow(b,k+1,p))*I(k+1))%p
  if f(x,2)!=b*f(x,1)%p:continue
  S=(b*f(x,2)-f(x,3))*I(Q[x]*(c-b))%p
  fc=(f(t,1),f(t,2),(f(t,3)+Q[t]*(d-b)*S)%p)
  if (fc[2]-(b+c)*fc[1]+b*c*fc[0])%p:continue
  L.append((z,x,t,S))
 return L
def run():
 count=Counter()
 W0=quads(9);assert len(W0)==165
 meshes=[]; pure=[]
 for j,W in enumerate(W0,1):
  if not W[1]:
   count['excluded W1=0']+=1
   continue
  C=tuple(x for x in W if x)
  assert len(C)==9
  G={x:(x-1)*I(x*Hprime(C,x))%p for x in C}
  assert not G[1] and all(G[x]for x in C if x!=1)
  meshes.append((j,C,[W[x]for x in C],[G[x]for x in C],W[0]))
  count['eligible meshes']+=1
  for a,b in [(1,z)for z in F]+[(0,1)]:
   Q={x:G[x]*(a+b*x)%p for x in C}
   assert sum(bool(s)for s in Q.values())>=7
   assert all(sum(Q[x]*pow(x,r,p)for x in C)%p==0 for r in range(1,7))
   d,v=dir_cut(W,C,Q);count['pure dual nullity '+str(d)]+=1
   if v is None:continue
   count['pure after square']+=1
   T=tails(W,C,Q)
   if T:
    count['pure shapes with terminal survives']+=1
    count['pure terminal tuples']+=len(T)
    pure.append((j,a,b,[Q[x]for x in C],T))
 print(dict(count))
 with open('meshes.txt','w') as f:
  print(len(meshes),file=f)
  for j,C,w,g,old in meshes:
   print(j,old,file=f)
   for a in (C,w,g):print(*a,file=f)
 with open('pure.txt','w')as f:
  print(len(pure),file=f)
  for j,a,b,Q,T in pure:
   print(j,a,b,len(T),file=f);print(*Q,file=f)
   for v in T:print(*v,file=f)
 Path('diagnostic.json').write_text(json.dumps((meshes,pure),separators=(',',':'))+'\n')
if __name__=='__main__':run()
