#!/usr/bin/env python3
"""Independent, standard-library replay using raw column spans (not C++ rows)."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json
p=13
inv=lambda x:pow(x%p,p-2,p)
def red(v,B):
 for j,w in B:
  t=v[j]
  if t:v=tuple((x-t*y)%p for x,y in zip(v,w))
 return v
def basis(vectors):
 B=[]
 for v in vectors:
  v=red(tuple(v),B)
  j=next((k for k,z in enumerate(v)if z),None)
  if j is not None:B.append((j,tuple(x*inv(v[j])%p for x in v)))
 return tuple(B)
def interpolation(v):
 def out(y):
  s=0
  for a,w in v:
   q=w
   for b,_ in v:
    if a!=b:q=q*(y-b)*inv(a-b)%p
   s+=q
  return s%p
 return out
def actual(rows,mode):
 passes=Counter();fails=Counter();ca=Counter()
 for row in rows:
  if row['mode']!=mode:continue
  ca['seeds']+=1
  y=[(1-t)%p for t in row['x']];w=row['w'];U=row['u']
  actions=[i for i in range(1,10)if U[i]]
  nulls=[i for i in range(1,10)if not U[i]]
  assert len(nulls)<2
  for i in actions:
   if not w[i]:continue
   ca['first']+=1
   a=y[i];u=[-a*a*w[i]*inv(2*U[i])*v%p for v in U]
   assert u[i] and u[0]==0
   observations=[(co,yj*co%p,yj*yj*co%p,yj**3*co%p,uj,yj*uj%p)for yj,co,uj in zip(y,w,u)]
   @lru_cache(None)
   def observed(mask):
    return basis(observations[i] for i in range(10)if mask>>i&1)
   for j in actions:
    if j==i:continue
    ca['second']+=1
    b=y[j]
    B=(b*b*w[j]*inv(2)+u[j])%p
    s=B*inv(a*w[i])%p
    Hb=s*u[i]*inv(u[j])%p
    Gb=(s*a*a*w[i]-b**3*w[j]*inv(3))*inv(u[j])%p
    Jb=(s*a**3*w[i]-b**4*w[j]*inv(4))*inv(u[j])%p
    G=interpolation([(a,2*a*inv(3)%p),(b,Gb)])
    H=interpolation([(a,0),(b,Hb)])
    for k in actions:
     if k in (i,j):continue
     c=y[k]
     # Solve the three real positive-anchor reads for (K_ca,K_cb).
     S=(c*c*w[k]*inv(2)+u[k])%p
     T=(c**3*w[k]*inv(3)+G(c)*u[k])%p
     Uc=H(c)*u[k]%p
     left=(a*w[i]%p,a*a*w[i]%p,u[i])
     right=(b*w[j]%p,b*b*w[j]%p,u[j])
     bb=basis((left,right))
     if any(red((S,T,Uc),bb)):continue
     z,h=next((z,h)for z in range(3)for h in range(z+1,3)
             if(left[z]*right[h]-left[h]*right[z])%p)
     df=inv(left[z]*right[h]-left[h]*right[z])
     tar=[S,T,Uc]
     r=(tar[z]*right[h]-tar[h]*right[z])*df%p
     t=(left[z]*tar[h]-left[h]*tar[z])*df%p
     assert all((r*q+t*v)%p==s for q,v,s in zip(left,right,tar))
     Jc=(r*a**3*w[i]+t*b**3*w[j]-c**4*w[k]*inv(4))*inv(u[k])%p
     Nc=(r*a*u[i]+t*b*u[j])*inv(u[k])%p
     J=interpolation([(a,a*a*inv(2)%p),(b,Jb),(c,Jc)])
     N=interpolation([(a,0),(b,a*Hb),(c,Nc)])
     tar=[(z*q%p,(z*z*q*inv(2)+h)%p,(z**3*q*inv(3)+G(z)*h)%p,
            (z**4*q*inv(4)+J(z)*h)%p,H(z)*h%p,N(z)*h%p)
           for z,q,h in zip(y,w,u)]
     ca['third']+=1
     def dfs(mask,n):
      passes[n]+=1
      if n==10:return
      M=observed(mask)
      for v in range(1,10):
       if mask>>v&1:continue
       if any(red(tar[v],M)):fails[n]+=1
       else:dfs(mask|(1<<v),n+1)
     aa=(1<<0)|(1<<i)|(1<<j)|(1<<k)
     dfs(aa,4)
     if nulls and not w[nulls[0]]:
      # The sole completely invisible input can appear in any of
      # the three initial positions; its raw column is still present.
      for _ in range(3):dfs(aa|(1<<nulls[0]),5)
 assert not passes[6]
 print("mode",mode,"seeds",ca['seeds'],"first",ca['first'],"second",ca['second'],"third",ca['third'])
 print("pass lengths:",*(passes[k]for k in range(11)))
 print("fail outgoing:",*(fails[k]for k in range(11)))
if __name__=='__main__':
 R=json.loads(Path('seeds.json').read_text())
 for mode in (0,1):actual(R,mode)
