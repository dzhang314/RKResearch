#!/usr/bin/env python3
"""Exact m=8 mixed rank-one F13 cofactor and terminal-three reduction."""
from scalars import *
from itertools import product, permutations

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

def eight():
 W8=quads(8);assert len(W8)==42
 cases=[];wrows=[];tails=[]
 for k,W in enumerate(W8,1):
  if not W[1]:
   print('mesh rejected because endpoint mass is zero',k)
   continue
  C=tuple(x for x in W if x);H={x:Hprime(C,x)for x in C}
  G={x:(x-1)*I(x*H[x])%p for x in C}
  a=[[W[x]*pow(x,j,p)%p for x in C]for j in range(5)]
  b=[[G[x]*pow(x,j,p)%p for x in C]for j in range(2)]
  d=kernel(a+b)
  assert len(d)==1 and all(d[0][i]for i,x in enumerate(C)if x!=1)
  assert all(G[x]for x in C if x!=1) and not G[1]
  wrows.append((k,C,[W[x]for x in C],d[0]))
  S0=[x for x in C if not W[x]]
  if not S0:
   # Constant profile and nonzero degree<=1 barycentric numerator.
   pass
  # If the barycentric numerator is zero, its different arbitrary
  # zero-weight coordinates must pass the same two linear probes.
  assert len(S0)<=2
  for v in product(F,repeat=len(S0)):
   if not any(v):continue
   assert any(sum(c*G[x]*pow(x,j,p)for x,c in zip(S0,v))%p for j in (0,1))
  for a,b in [(1,i)for i in F]+[(0,1)]:
   if any((a+b*x)%p for x in S0):continue
   Wv={x:(a+b*x)*I(W[x]*H[x])%p for x in C if W[x]}
   for zz in product(F,repeat=len(S0)):
    q={**Wv,**dict(zip(S0,zz))}
    if any(sum(G[x]*pow(x,j,p)*q[x]for x in C)%p for j in (0,1)):continue
    ss=[sum(W[x]*pow(x,j,p)*q[x]**2 for x in C)%p for j in (0,1)]
    assert any(ss)
    cases.append((k,a,b,ss))
  # K(D2)⊂D3 forces projected updates to lie in the first leak line,
  # so only the fourth primitive can bring a second affine direction.
  R={(1-x)%p:W[x]*I(G[x])%p for x in C if x!=1 and W[x]}
  for z,x,t in permutations(R,3):
   a=[0]+[-R[z]*pow(z,j+1,p)*I(j+1)%p for j in (1,2,3)]
   f=lambda q,j:(R[q]*pow(q,j+1,p)*I(j+1)+a[j])%p
   if f(x,2)!=z*f(x,1)%p:continue
   d=(z*f(x,2)-f(x,3))*I(x-z)%p
   ts=[(f(t,j)+(t-z)*d*(j==3))%p for j in (1,2,3)]
   if (ts[2]-(z+x)*ts[1]+z*x*ts[0])%p:continue
   tails.append((k,z,x,t,d))
 assert len(wrows)==41
 assert len(cases)==2
 assert len(tails)==28
 return cases,wrows,tails

if __name__=='__main__':
 cases,wrows,tails=eight()
 print('constant dual ordinary coordinates units in admissible meshes',len(wrows))
 for k,C,W,l in wrows: print('mesh',k,C,tuple(W),tuple(l))
 print('one-line nonzero numerator linear survivors and square-test residues',cases)
 print('possible last three scored ordinary reflected clocks and affine fourth slope',len(tails))
 for t in tails: print(*t)
