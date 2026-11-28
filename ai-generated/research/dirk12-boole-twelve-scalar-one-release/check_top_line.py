"""Exact rank-safe prime filters for the rational one-release survivors."""
from fractions import Fraction as Q
from itertools import permutations
from functools import cache
from collections import Counter
from hashlib import sha256
from pathlib import Path
from math import prod
from sys import argv
from mesh_base import weights
import json

def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
@cache
def weights_cached(X):return weights(X)

def mod(x,p):
 return x.numerator*pow(x.denominator,-1,p)%p
def afm(A,b,n,p):
 R=[list(x)+[y] for x,y in zip(A,b,strict=True)]
 piv=[]; i=0
 for k in range(n):
  v=next((v for v in range(i,len(R)) if R[v][k]),None)
  if v is None:continue
  R[i],R[v]=R[v],R[i]
  d=pow(R[i][k],-1,p); R[i]=[d*x%p for x in R[i]]
  for v in range(len(R)):
   if v!=i and R[v][k]:
    d=R[v][k]
    R[v]=[(a-d*b)%p for a,b in zip(R[v],R[i],strict=True)]
  piv.append(k);i+=1
 if i!=min(n,len(R)):return 'unguarded',None
 if any(R[v][-1] for v in range(i,len(R))):return 'low incompatible',None
 V=[0]*n
 for j,k in enumerate(piv):V[k]=R[j][-1]
 W=None
 if n>i:
  assert n==i+1
  l=next(k for k in range(n) if k not in piv);W=[0]*n;W[l]=1
  for j,k in enumerate(piv):W[k]=-R[j][l]%p
 return 'ok',(V,W)

def modular_data(X,W,G,early,other,P,copies):
 xm={z:mod(z,P) for z in X}
 if len(set(xm.values()))!=len(X):raise ValueError
 wm={z:mod(W[z],P)for z in X}
 gm={z:mod(G[z],P)for z in G}
 yf={z:1-xm[z] for z in X}
 wk={z:[wm[z]*pow(yf[z],k,P)%P for k in range(6)]for z in X}
 xt={z:xm[z]*gm[z]%P for z in G}
 i2=pow(2,-1,P);i3=pow(3,-1,P);i4=i2*i2%P;i5=pow(5,-1,P)
 def row(V):
  z=V[-1]; y=yf[z]; n=len(V)
  vec=[[wk[t][k] for t in V]for k in range(4)]+[[gm[t]for t in V]]
  w=wk[z]; h=gm[z]
  rhs=[w[1],w[2]*i2%P,(w[3]*i3+h)%P,
       (w[4]*i4+3*y*h*i2)%P,(y*h*i2)%P]
  ans,dat=afm(vec,rhs,n,P)
  if dat is None:return ans,None
  b,k=dat; u=[wk[t][4]for t in V]; v=[xt[t]for t in V]
  base=tuple(z%P for z in (dot(b,u)-w[5]*i5,dot(b,v)))
  return ans,(base,tuple(z%P for z in (dot(k,u),dot(k,v)))if k else None)
 fix=[]
 for i in range(len(early)):
  nam,b=row(early[:i+1])
  if not b:raise ValueError
  fix.append(b[0])
 rad={e:row(early+(e,)) for e in other}
 def gate(e,f,rest):
  tag,b=rad[e]
  if not b:return tag
  tag,c=row(early+(e,f))
  if not c:return tag
  def v(z):
   x=xm[z]
   return x*prod(x-xm[t] for t in (*copies,*rest))%P
  d=[sum(v(z)*a[k]for z,a in zip((*early,e,f),(*fix,b[0],c[0]),strict=True))%P for k in range(2)]
  slope=c[1]; assert slope is not None
  if (d[0]*slope[1]-d[1]*slope[0])%P:return 'top line incompatible'
  return 'unguarded'
 return gate

copies=(Q(2,3),Q(1,2),Q(1,3)); C=Counter()
data=Path(argv[1]).read_bytes()
assert sha256(data).hexdigest()=='0201b00896d67658424180fb4d6eb9160b8743d816601f1925b861fb7c95168c'
CAND=json.loads(data); assert len(CAND)==5412
for ix,(nodes,p,q,r,q1,q2,q3) in enumerate(CAND):
 X=tuple(map(Q,nodes)); W=weights_cached(X); p,q,r,q1,q2,q3=map(Q,(p,q,r,q1,q2,q3))
 U=tuple(z for z in X if z not in (0,1)); early=(Q(1),p,q,r)
 g={z:1/(z*prod(z-v for v in U if v!=z)) for z in U}
 v1=W[p]*q1/g[p];v2=W[q]*q2/g[q]; b=(v2-v1)/(q-p); a=v1-b*p
 G={z:(a+b*z)*g[z] for z in U};G[Q(1)]=Q(0)
 other=tuple(z for z in U if z not in (*early,*copies))
 opts=list(permutations(other,2)); assert len(opts)==12
 for prime in (1009,1013,1019,1031):
  if not opts:break
  try:
   gate=modular_data(X,W,G,early,other,prime,copies)
  except ValueError:
   continue
  left=[]
  for e,f in opts:
   rest=tuple(t for t in other if t not in (e,f))
   why=gate(e,f,rest)
   if why=='unguarded':left.append((e,f))
   else:C[why]+=1
  opts=left
 assert not opts, (ix,opts)
assert dict(C)=={'top line incompatible':64944}
print('rational early charts:',len(CAND))
print('ordered next-two actual positions excluded by full-rank top-line determinant:',C['top line incompatible'])
print('remaining rational charts with those first five positions: 0')
