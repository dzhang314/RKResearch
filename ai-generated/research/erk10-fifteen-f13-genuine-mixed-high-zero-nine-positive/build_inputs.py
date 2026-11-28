#!/usr/bin/env python3
"""Deterministic scalar data for distinct physical clocks with one high x=0."""
from nine_seeds import *
from collections import Counter
S=Counter(); keep=[];mesh=[]
for i,W in enumerate(quads(9),1):
 if not W[1]:continue
 X=tuple(x for x in W if x)
 G={x:(x-1)*I(x*Hprime(X,x))%p for x in X}
 mesh.append((i,W[0],X,[W[x]for x in X],tuple(G.values())))
 for a,b in [(1,u)for u in F]+[(0,1)]:
  V={x:G[x]*(a+b*x)%p for x in X}
  d0,d=dir_cut(W,X,V)
  S[d0]+=1
  if d is not None:keep.append((i,a,b,[V[x]for x in X],d))
assert len(mesh)==156 and len(keep)==169
with open('meshes.txt','w')as f:
 print(len(mesh),file=f)
 for i,W0,x,w,g in mesh:
  print(i,W0,file=f)
  for l in (x,w,g):print(*l,file=f)
with open('hidden.txt','w')as f:
 print(len(keep),file=f)
 for i,a,b,v,d in keep:
  print(i,a,b,file=f);print(*v,file=f);print(*d,file=f)
print('visible-dual nullity',dict(S),'hidden-u candidates',len(keep))
