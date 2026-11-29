from field import *
from pathlib import Path
from itertools import combinations
def rows(A,qs,n):
 RR=calc(A,n)
 bw=[[qs[k][0]]+[N(0)]*6+qs[k][1:]for k in range(1,4)]
 return [[dot(b,r)-moments(k,S[i]-1)for k,b in enumerate(bw,1)] for i,r in enumerate(RR)]
def free(A,sites):
 R=calc(A[:8],5);o=[]
 for i in range(3,8):
  for j in range(2,i):
   u=solve(R,[sites[j]**(k-1)for k in S[:len(R)]]);dx=[-a for a in u]+[N(h==j) for h in range(2,i)]
   o.append((6+i,dx))
 return o
def cats(R):
 c={}
 for i,(t,e) in enumerate(zip(T,R)):
  if all(S[j]<=5 for j in t):tag='flat'
  elif S[i]==7:tag='u6'
  elif len(t)==2:tag='l6'
  elif all(S[j]<=5 for j in T[t[0]]):tag='uf7'
  else:tag='uu6'
  c[i]=tag
 return c
def linear(A,sites,qs):
 d=free(A,sites);r=rows(A,qs,8);C=cats(r);cols=[]
 for k,dx in d:
  B=A[:];B[k]=[a+b for a,b in zip(B[k],dx)]
  X=rows(B,qs,8);cols.append([[u-v for u,v in zip(rt,st)]for rt,st in zip(X,r)])
 eq={(i,j):[c[i][j]for c in cols]+[-val]for i,r0 in enumerate(r)for j,val in enumerate(r0)}
 return d,r,C,eq
