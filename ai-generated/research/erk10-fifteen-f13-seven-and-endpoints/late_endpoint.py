#!/usr/bin/env python3
"""Undivided final four moment conditions, plus exact seven-site endpoint anchors."""
from itertools import combinations,permutations
from collections import Counter
from scalar import points,gammas,monic,moment,prod,I,P
def mul(x,y):
 a=[0]*(len(x)+len(y)-1)
 for i,r in enumerate(x):
  for j,s in enumerate(y):a[i+j]=(a[i+j]+r*s)%P
 return a
def prim(x):
 return [0]+[a*I[i+1]%P for i,a in enumerate(x)]
def gates(q,t,u,v):
 M=monic([0,0,q,q])
 U=monic([1,u,v])
 V=mul(U,[-t,1])
 J=mul(U,prim(M));K=mul(V,M)
 return [moment(J,0),moment(J,1),moment(K,0),moment(K,1)]
def case7():
 D=Counter();R=[]
 for j,W in enumerate(points(7)):
  V=[i for i in W if i not in (0,1)]
  Hall=[0,*V]
  G={v:I[prod([1-v]+[v-z for z in Hall if z!=v])]for v in Hall}
  for p,c in permutations(V,2):
   q=2*p%P
   if q not in V or q==c:continue
   D['p,c']+=1
   aa=W[p]*p**3*I[4]*I[G[p]]%P
   bb=W[c]*c*c*(c-q)*I[4]*I[G[c]]%P
   # Scaled H_p=-W_p p^3/4, H_c=W_c c²(c-q)/4 must agree
   # after projection to the same grade-three cofactor.
   if not aa or (aa+bb)%P:continue
   D['paid cofactor anchors']+=1
   S=set(V)-{p,q,c}
   for s in sorted(S):
    for t in sorted({0}|(S-{s})):
     u,v=sorted(({0}|S)-{s,t})
     D['guarded final labels']+=1
     X=gates(q,t,u,v)
     if any(X):continue
     D['all four terminal moments']+=1
     r=dict(mesh=j,p=p,q=q,c=c,s=s,t=t,u=u,v=v)
     R.append(r);print("seven-label surviving necessary geometry",r,flush=True)
 print('seven-label',dict(D),flush=True)
 return R
def case8():
 D=Counter();R=[]
 for j,W in enumerate(points(8)):
  V=[i for i in W if i not in (0,1)]
  for q in V:
   N=set(V)-{q}
   for s in sorted(N):
    for u,v in combinations(sorted({0}|(N-{s})),2):
     for t in sorted(({0}|N)-{s,u,v}):
      if 0 not in {t,u,v}:continue
      D['guarded final labels']+=1
      X=gates(q,t,u,v)
      if any(X):continue
      D['all four terminal moments']+=1
      r=dict(mesh=j,q=q,s=s,t=t,u=u,v=v)
      R.append(r);print("eight-label surviving necessary geometry",r,flush=True)
 print('eight-label',dict(D),flush=True)
 return R
if __name__=='__main__':
 # Do not infer full tableau existence from a surviving scalar projection.
 case7();case8()
