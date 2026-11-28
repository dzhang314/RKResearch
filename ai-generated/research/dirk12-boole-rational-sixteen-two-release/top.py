"""Finish both exact size-seven top triples for one-node-release survivors."""
from fractions import Fraction as Q
from pathlib import Path
import json
from mesh import weights,prod
from sys import argv
from itertools import permutations
from collections import Counter
def af(A,b,n):
 R=[list(x)+[y] for x,y in zip(A,b,strict=True)]
 piv=[]; i=0
 for k in range(n):
  v=next((v for v in range(i,len(R)) if R[v][k]),None)
  if v is None: continue
  R[i],R[v]=R[v],R[i]; d=R[i][k]; R[i]=[u/d for u in R[i]]
  for v in range(len(R)):
   if v!=i and R[v][k]:R[v]=[a-R[v][k]*b for a,b in zip(R[v],R[i],strict=True)]
  piv.append(k);i+=1
 if any(R[v][-1] for v in range(i,len(R))):return None
 V=[Q(0)]*n
 for j,k in enumerate(piv):V[k]=R[j][-1]
 K=[]
 for k in range(n):
  if k not in piv:
   W=[Q(0)]*n;W[k]=1
   for j,l in enumerate(piv):W[l]=-R[j][k]
   K.append(W)
 return V,K

def dot(v,w):return sum(a*b for a,b in zip(v,w,strict=True))
def build(x,W,G,copies):
 N=len(x); V=[]
 wt=[[W[z]*(1-z)**i for z in x]for i in range(6)]
 g=[G[z]for z in x]; xg=[z*G[z]for z in x]
 for i,z in enumerate(x):
  y=1-z;m=i+1
  a=[row[:m]for row in (*wt[:4],g)]
  v=W[z]; b=[v*y,v*y*y/2,v*y**3/3+g[i],v*y**4/4+3*y*g[i]/2,y*g[i]/2]
  r=af(a,b,m)
  if r is None:return 'low',None
  V.append(r)
 F=[[z**(k+1)*prod(z-a for a in copies)for z in x]for k in range(3)]
 base=[r[0] for r in V]; width=[(i,u)for i,(a,vs)in enumerate(V)for u in vs if x[i] not in copies and i]
 left=[]; right=[]
 for f in F:
  for b,z in ((wt[4],dot(f,wt[5])/5),(xg,Q(0))):
   left.append([f[i]*dot(v,b[:i+1])for i,v in width])
   right.append(z-sum(f[i]*dot(r,b[:i+1])for i,r in enumerate(base)))
 ans=af(left,right,len(width))
 if ans is None:return 'top',None
 for z,(i,u) in zip(ans[0],width,strict=True):
  base[i]=[a+z*b for a,b in zip(base[i],u,strict=True)]
 return 'verified linear', [row+[Q(0)]*(N-i-1)for i,row in enumerate(base)]


Y=json.load(open(argv[1]))
copies=(Q(2,3),Q(1,2),Q(1,3)); C=Counter()
for nodes,a,b,c,al in Y:
 X=tuple(map(Q,nodes));a,b,c,al=map(Q,(a,b,c,al));W=weights(X)
 U=[x for x in X if x not in (0,1)];G={z:al/(z*prod(z-v for v in U if z!=v))for z in U};G[Q(1)]=Q(0)
 for h in permutations(z for z in U if z not in (a,b,c,*copies)):
  x=(Q(1),a,b,c,*h,*copies)
  tag,K=build(x,W,G,copies);C[tag]+=1
  assert K is None
assert dict(C)=={'top':36}
print('full rational continuation counts',dict(C))
