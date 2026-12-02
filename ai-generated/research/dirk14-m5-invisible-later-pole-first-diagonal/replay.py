#!/usr/bin/env python3
"""Exact six-clean pencil rank and cubic three-head refusal."""
from math import prod,comb,isqrt
from itertools import permutations
D=[1,-27,225,-825,1485,-1287,429]
G=[0]+D
ROOTS={202751:[8122,39185,86172,116580,163567,194630],
       202987:[9318,19286,22445,180543,183702,193670]}
PROD={202751:[58225,70296,8629,167977],202987:[106155,28795,139231,182267]}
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
 assert roots==ROOTS[p] and 0 not in roots and 1 not in roots
 assert set(roots)=={(1-r)%p for r in roots}
 assert tr(D)==sc(hull(roots),D[-1])
 assert all((a-2*b)%p for a,b in permutations(roots+[1],2))
 assert all(inv(i) for i in range(1,15))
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
 n=0; products=[1]*4
 for A in permutations(R,5):
  a,b=A[:2]
  fr=[(a**3*(a-2*b)*va+b**3*(2*a-b)*vb)%p for va,vb in zip(V[a],V[b])]
  fs=[fr]
  for j in [3,4,5]:
   X=A[:j]; f=hull([0]+list(X)); bX=[J(f,x)*inv(prod((x-z)%p for z in X if z!=x))%p for x in X]
   fs.append([sum(w*V[x][j1] for w,x in zip(bX,X))%p for j1 in range(5)])
  a6=next(r for r in R if r not in A)
  al=(1-a6)%p
  X=A[:5]
  ff=hull([0]+list(X))
  Jrow={y:[J(ff,y)*v%p for v in V[y]] for y in R}
  Q=[]
  # Use the first four points to interpolate the degree-at-most-three polynomial fixed by j=5.
  for col in range(5):
   fit=interp(X[:4],[Jrow[y][col] for y in X[:4]])
   Q.append((Jrow[a6][col]-ev(fit,a6))%p)
  g=[fs[0],fs[3],Q]
  M1=[row[:3] for row in g]
  det1=det(M1)
  assert det1
  def newPol(index):
   ans=[]
   for j in range(3):
    m=[list(row) for row in M1]
    for k,row in enumerate(m):row[j]=-g[k][index]
    ans.append(det(m))
   return ans+[0]*(index-3)+[det1]
  P1=newPol(3)
  assert P1[-1] and all(sum(x*y for x,y in zip(r,P1))%p==0 for r in g)
  a2=[3*al**2*inv(10)%p,-6*al*inv(5)%p,1]
  assert J([0]+a2,al)==J([0,0]+a2,al)==0
  def shape(P):
   T=interp(A,[sum(v*c for v,c in zip(Jrow[r],P))%p for r in A])
   assert len(T)<=4
   assert ev(T,a6)==sum(u*v for u,v in zip(Jrow[a6],P))%p
   # T(1-x)
   T0=[]
   for j,c in enumerate(T):
    T0=ad(T0,sc(hull([1]*j),c*((-1)**j)))
   return T0
  def coeff(P,j):return P[j] if j<len(P) else 0
  TH=shape(P1)
  uu=[rem(f,P1) for f in (G,mul(TH,a2))]
  dd=[det([[coeff(f,j) for f in uu] for j in (i,k)]) for i,k in [(0,1),(0,2),(1,2)]]
  assert all(dd)
  products=[u*v%p for u,v in zip(products,[det1]+dd)]
  n+=1
 assert n==720 and products==PROD[p], (p,n,products)
 print(p,n,'pencil rank and three cubic minors:',*products)

if __name__=='__main__':
 for p in ROOTS:
  run(p)
