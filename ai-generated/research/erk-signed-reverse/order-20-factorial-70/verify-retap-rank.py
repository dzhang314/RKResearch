#!/usr/bin/env python3
"""Exact rational rank cap and partial shear facts for the 225-gain ERK20 family."""
from fractions import Fraction
from hashlib import sha256
import json, subprocess as sp, sys
R=sys.argv[1] if len(sys.argv)>1 else "."
ref='b87469f307f8cbc24cf62bb2fce74f7e6ca613fe'
p='ai-generated/research/erk-signed-reverse/order-20-factorial-70/tableau-20-factorial-70.json'
raw=sp.check_output(['git','-C',R,'show',f'{ref}:{p}'])
assert sha256(raw).hexdigest()=='172b4074ca84dc5546907eacc434780a980662b1bfaa51c99e6b43ecab2e5e44'
data=json.loads(raw)

from math import gcd,lcm
from collections import defaultdict
F=Fraction
n=70; u=53; v=54; npref=54; head=27; m=69
az=[[F(x)for x in r]+[F(0)]*(n-len(r))for r in data['A']]
bz=list(map(F,data['b']))
def fold(row):return row[:u]+[row[u]+row[v]]+row[v+1:]
ar=[fold(r)for r in az[:u]]+[[(x+y)/2 for x,y in zip(fold(az[u]),fold(az[v]),strict=True)]]+[fold(r)for r in az[v+1:]]
ar[u][0]+=ar[u][u];ar[u][u]=0
br=fold(bz)
assert all(not any(r[i:]) for i,r in enumerate(ar))
c=[sum(r)for r in ar]
P=[r[:npref] for r in ar[:npref]]; C=c[:npref]
T=[r[npref:]for r in ar[npref:]]; cl=c[npref:];bl=br[npref:]
H=[r[:head]for r in ar[:head]];ch=c[:head]
B=[r[:head]for r in ar[head:]]
dot=lambda v,w:sum(a*b for a,b in zip(v,w,strict=True))
act=lambda A,v:[dot(r,v)for r in A]
had=lambda v,w:[a*b for a,b in zip(v,w,strict=True)]
powr=lambda c,j:[x**j for x in c]
def RED(D,vs):
 v=list(vs)
 for i,w in D:
  if v[i]:v=[a-v[i]*b for a,b in zip(v,w,strict=True)]
 return v
def add(D,v):
 v=RED(D,v)
 i=next((i for i,a in enumerate(v) if a),None)
 if i is not None:D.append((i,[x/v[i]for x in v]))
def span(vs):
 B=[]
 for v in vs:add(B,v)
 return B
def q(d,A,c):
 return [d*a-b for a,b in zip(act(A,powr(c,d-1)),powr(c,d),strict=True)]
pool=defaultdict(list)
for j in range(head,npref):pool[C[j]].append(j)
lam=[F(0)]*npref;lam[0]=1;lam[u]=-1
Z=[lam]
for xs in pool.values():
 for a in xs[1:]:
  r=[F(0)]*npref;r[xs[0]]=1;r[a]=-1;Z.append(r)
comm=list(pool)[:10]
selected=list(map(F, ('5/6','11/12','7/6','-1/4','-1/12','1/12')))
for x in selected:
 X=comm+[x]; ww=[]
 for y in X:
  w=F(1)
  for z in X:
   if z!=y:w/=y-z
  ww.append(w)
 den=lcm(*(w.denominator for w in ww)); w0=[int(den*w)for w in ww]; g0=gcd(*w0)
 r=[F(0)]*npref
 for y,w in zip(X,w0,strict=True):r[pool[y][0]]=F(w//g0)
 assert all(dot(r,powr(C,d))==0 for d in range(10))
 Z.append(r)
K=span(Z)
assert len(K)==15
mu=[F(0)]*npref;mu[30]=1;mu[52]=-1
assert C[30]==C[52]==F(1,2)
muP=[dot(mu,t)for t in zip(*P,strict=True)]
assert not any(RED(K,mu)) and not any(RED(K,muP))
GH=[[]];G=[[]];dimg=[]
for d in range(1,13):
 products=span(had(x,y)for a in range(2,d-1) for _,x in GH[a] for _,y in GH[d-a])
 pp=[v for _,v in products]
 ya=GH[-1]; Y=ya.copy()
 for _,vec in ya:
  add(Y,act(H,vec));add(Y,had(ch,vec))
 add(Y,q(d,H,ch))
 for v in pp:add(Y,v)
 GH.append(Y)
 if d<=9:
  assert not any(q(d,ar,c)[head:])
  assert all(not any(act(B,w))for j,w in ya)
 F0=G[-1];D=F0.copy()
 for _,x in F0:
  add(D,act(P,x));add(D,had(C,x))
 add(D,q(d,P,C))
 for v in pp:add(D,v+[F(0)]*(npref-head))
 G.append(D)
 assert all(dot(mu,x)==0 for _,x in D)
 E=span([v for _,v in D]+[powr(C,j)for j in range(d+1)])
 R=span([act(Z,v)for _,v in E])
 dimg.append(len(R))
 print('grade',d,'head, input ranks',len(E),len(R),flush=True)
assert dimg==[0]*9+[7,11,14]
assert all(dot(mu,powr(C,j))==0 for j in range(13))
tests=[dot(muP,v)for _,v in E]
assert any(tests)
z=dot(muP,powr(C,12))
print('gauge detection via bush power:',z if len(str(z))<200 else '(large)',flush=True)
if not z:
 y=next(t for t in tests if t)
 print('gauge detection via basis vector:',y if len(str(y))<200 else '(large)',flush=True)
U=[span([bl])]
for d in range(1,8):
 D=U[-1].copy()
 for _,v in U[-1]:
  add(D,[dot(v,x)for x in zip(*T,strict=True)]);add(D,had(cl,v))
 U.append(D)
ranks=list(map(len,U))
assert ranks==[1,2,4,6,9,11,14,15]
print('exact reverse ranks',ranks,flush=True)
D0=[0]+dimg+[15]*6
U0=ranks+[15]
bounds=sum((U0[d]-(U0[d-1] if d else 0))*D0[18-d] for d in range(9))
assert bounds==218
print('exact graded tensor envelope:',bounds,'minus two visible partial gauge dimensions',flush=True)
