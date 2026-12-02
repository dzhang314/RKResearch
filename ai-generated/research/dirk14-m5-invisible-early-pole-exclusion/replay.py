#!/usr/bin/env python3
"""Exact split-root cutoff and anchored grade-eight determinant census."""
from math import prod,comb,isqrt
from itertools import permutations
D=[1,-27,225,-825,1485,-1287,429]
G=[0]+D
EXPECTED={
 202751:([8122,39185,86172,116580,163567,194630],[134949,78753,70437,5415,173286,151528]),
 202987:([9318,19286,22445,180543,183702,193670],[40831,42437,126591,103200,79522,10900]),
}
def run(p):
 assert all(p%i for i in range(2,isqrt(p)+1)) and D[-1]%p
 inv=lambda a:pow(a%p,-1,p)
 def tr(f):
  r=[z%p for z in f]
  while r and not r[-1]:r.pop()
  return r
 def ev(f,x):
  t=0
  for y in reversed(f): t=(t*x+y)%p
  return t
 def mul(a,b):
  if not a or not b:return []
  r=[0]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):r[i+j]=(r[i+j]+x*y)%p
  return tr(r)
 def ad(a,b):
  return tr([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
 def neg(a):return [-x for x in a]
 def sc(a,t):return tr([u*t for u in a])
 def sub(a,b):return ad(a,neg(b))
 def hull(xs):
  ans=[1]
  for x in xs:ans=mul(ans,[-x,1])
  return ans
 def J(P,x):return sum(c*pow(x,i+1,p)*inv(i+1) for i,c in enumerate(P))%p
 def integ(P):return [0]+[c*inv(j+1)%p for j,c in enumerate(P)]
 def det(a):
  a=[list(r) for r in a]; d=1
  for i in range(len(a)):
   j=next((j for j in range(i,len(a)) if a[j][i]%p),None)
   if j is None:return 0
   if i!=j:a[i],a[j]=a[j],a[i];d=-d
   v=a[i][i]%p; d=d*v%p; k=inv(v)
   for j in range(i+1,len(a)):
    scale=k*a[j][i]%p
    for l in range(i+1,len(a)):a[j][l]=(a[j][l]-scale*a[i][l])%p
  return d%p
 def rem(a,b):
  a=tr(a); b=tr(b)
  z=inv(b[-1])
  while len(a)>=len(b):
   i=len(a)-len(b);f=a[-1]*z%p
   a=sub(a,[0]*i+sc(b,f))
  return a
 def resultant(f,g):
  f,g=tr(f),tr(g);m=len(f)-1;n=len(g)-1
  return det([[0]*i+f+[0]*(n-1-i) for i in range(n)]+[[0]*i+g+[0]*(m-1-i) for i in range(m)])
 def interp(X,V):
  ans=[]
  for x,v in zip(X,V):
   A=hull(t for t in X if t!=x)
   ans=ad(ans,sc(A,v*inv(ev(A,x))))
  return ans
 roots=[x for x in range(p) if ev(D,x)==0]
 assert roots==EXPECTED[p][0] and 0 not in roots and 1 not in roots
 assert set(roots)=={(1-r)%p for r in roots}
 assert tr(D)==sc(hull(roots),D[-1])
 assert all((a-2*b)%p for a,b in permutations(roots+[1],2))
 R=roots
 gp=[i*v for i,v in enumerate(G)][1:]
 W={}
 V={}
 for y in R:
  t=(1-y)%p; card=hull(x for x in roots+[0,1] if x!=t)
  b=J(card,1)*inv(ev(card,t))%p
  W[y]=ev(gp,t)*b%p
  assert W[y]
  V[y]=[pow(t,j,p)*W[y]%p for j in range(5)]
 gd=[1]*6; count=0
 LL=lambda n:[(-1)**(n-j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]
 H8=ad(LL(6),LL(7))
 for A in permutations(R,5):
  a,b=A[:2]
  fr=[(a**3*(a-2*b)*va+b**3*(2*a-b)*vb)%p for va,vb in zip(V[a],V[b])]
  fs=[fr]
  for j in [3,4,5]:
   X=A[:j]; f=hull([0]+list(X)); bX=[J(f,x)*inv(prod((x-z)%p for z in X if z!=x))%p for x in X]
   fs.append([sum(w*V[x][j1] for w,x in zip(bX,X))%p for j1 in range(5)])
  P=[(-1)**j*det([row[:j]+row[j+1:] for row in fs])%p for j in range(5)]
  assert P[-1] and all(ev(P,x) for x in roots+[0])
  assert all(sum(x*y for x,y in zip(row,P))%p==0 for row in fs)
  Ts=[]
  for j in [3,4,5]:
   X=A[:j]; f=hull([0]+list(X)); vs=[J(f,x)*W[x]*ev(P,1-x)%p for x in X]
   T=interp(X,vs)
   assert len(T)<=j-1
   assert len(T)==j-1, (p,A,j,T)
   assert all(ev(T,x)==v for x,v in zip(X,vs))
   Ts.append(T)
  a6=next(r for r in R if r not in A)
  al=(1-a6)%p
  I0=integ(mul([0,-al,1],P))
  I1=integ([0]+mul([0,-al,1],P))
  ha=ev(H8,al)
  assert ha
  F0=sub(sc(I0,ha),sc(H8,ev(I0,al)))
  F1=sub(sc(I1,ha),sc(H8,ev(I1,al)))
  cs=[rem(f,P) for f in [F1,F0,G,[0]+G]]
  M=[[c[j] if j<len(c) else 0 for c in cs] for j in range(4)]
  lin=det(M)
  vl=[t[-1] for t in Ts]+[resultant(Ts[0],Ts[1]),resultant(Ts[1],Ts[2]),lin]
  assert all(vl), (p,A,vl)
  count+=1
  gd=[x*y%p for x,y in zip(vl,gd)]
 assert count==720 and gd==EXPECTED[p][1], (p,count,gd)
 print(p, '720 real chronology tuples; six exact products:', *gd)

if __name__=='__main__':
 for p in EXPECTED:
  run(p)
