#!/usr/bin/env python3
"""Exact determinant, augmented contact and cubic saturation replay."""
from math import prod,comb,isqrt
from itertools import permutations
D=[1,-27,225,-825,1485,-1287,429]
G=[0]+D
ROOTS={202751:[8122,39185,86172,116580,163567,194630],
       202987:[9318,19286,22445,180543,183702,193670]}
EXPECTED={202751:[25265,13603,181813,90333,95026,64027,38199],
          202987:[115799,91447,149391,29367,28481,102051,105992]}
CUBIC={202751:[84869,32204,94512],202987:[5214,73444,165667]}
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
 def div(a,b):
  a=tr(a); b=tr(b)
  z=inv(b[-1]); q=[0]*max(0,len(a)-len(b)+1)
  while len(a)>=len(b):
   i=len(a)-len(b); f=a[-1]*z%p
   q[i]=f
   a=sub(a,[0]*i+sc(b,f))
  return tr(q),a
 def rem(a,b):return div(a,b)[1]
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
 LL=lambda n:[(-1)**(n-j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]
 H8=ad(LL(6),LL(7)); H9=ad(LL(5),LL(6))
 n=0; allprod=[1]*7; cubic_products=[1]*3
 def coeff(f,i):return f[i] if i<len(f) else 0
 def gcd(f,g):
  while g:f,g=g,rem(f,g)
  return sc(f,inv(f[-1])) if f else []
 for A in permutations(R,5):
  a,b=A[:2]
  fr=[(a**3*(a-2*b)*va+b**3*(2*a-b)*vb)%p for va,vb in zip(V[a],V[b])]
  fs=[fr]
  for j in [3,4,5]:
   X=A[:j]; f=hull([0]+list(X)); bX=[J(f,x)*inv(prod((x-z)%p for z in X if z!=x))%p for x in X]
   fs.append([sum(w*V[x][j1] for w,x in zip(bX,X))%p for j1 in range(5)])
  P=[(-1)**j*det([row[:j]+row[j+1:] for row in fs])%p for j in range(5)]
  P1=[(-1)**j*det([row[:j]+row[j+1:4] for row in [fs[i] for i in (0,2,3)]])%p for j in range(4)]
  assert P[-1] and P1[-1]
  assert all(sum(u*v for u,v in zip(r,P))%p==0 for r in fs)
  assert all(sum(u*v for u,v in zip(fs[k],P1))%p==0 for k in (0,2,3))
  assert all(ev(P,x) for x in roots+[0])
  a6=next(r for r in R if r not in A)
  al=(1-a6)%p; be=(1-A[-1])%p
  assert ev(H8,al)
  H=sc(H9,ev(H8,al)); H=sub(H,sc(H8,ev(H9,al)))
  def checks(B):
   Ia=integ(mul([0,-al,1],B))
   Ib=integ([0]+mul([0,-al,1],B))
   ha=ev(H8,al)
   K0=sub(sc(Ia,ha),sc(H8,ev(Ia,al)))
   K1=sub(sc(Ib,ha),sc(H8,ev(Ib,al)))
   cs=[rem(f,B) for f in [K1,K0,G,[0]+G]]
   M=[[coeff(c,j) for c in cs] for j in range(4)]
   lin=det(M)
   cs=[rem(f,B) for f in [H,G,[0]+G,[0,0]+G]]
   cb=det([[coeff(c,j) for c in cs] for j in range(4)])
   app=[ev(K1,be),ev(K0,be),0,0]
   mins=[det(M[:i]+M[i+1:]+[app]) for i in range(4)]
   return [lin,cb]+mins
  zs=list(range(8))
  rr=list(zip(*(checks(ad(P,sc(P1,t))) for t in zs)))
  pp=[interp(zs,w) for w in rr]
  assert all(checks(ad(P,sc(P1,8)))[k]==ev(w,8) for k,w in enumerate(pp))
  assert [len(t)-1 for t in pp]==[7,6,7,7,7,7]
  fa=mul([ev(P,0),ev(P1,0)],[ev(P,al),ev(P1,al)])
  assert len(fa)==3
  p0,r0=div(pp[0],fa); p1,r1=div(pp[1],fa)
  assert not r0 and not r1 and len(p0)==6 and len(p1)==5 and gcd(p0,p1)==[1]
  assert len(gcd([ev(P,0),ev(P1,0)],[ev(P,al),ev(P1,al)]))==1
  A0=integ(mul([0,-al,1],P1)); A1=integ([0]+mul([0,-al,1],P1))
  X0=sub(sc(A0,ev(H8,al)),sc(H8,ev(A0,al)))
  X1=sub(sc(A1,ev(H8,al)),sc(H8,ev(A1,al)))
  col=[rem(f,P1) for f in (X1,X0,G)]
  gd=det([[coeff(c,j) for c in col] for j in range(3)])
  allprod=[u*v%p for u,v in zip(allprod,[gd]+[v[-1] for v in pp])]
  gg=pp[0]
  for v in pp[2:]:gg=gcd(gg,v)
  assert gd and gg==[1]
  def early_head_res(B):
   Ts=[]
   for k in (4,5):
    X=A[:k]; f=hull([0]+list(X))
    vs=[J(f,x)*W[x]*ev(B,1-x)%p for x in X]
    T=interp(X,vs)
    assert len(T)<=k-1
    assert all(ev(T,x)==v for x,v in zip(X,vs))
    Ts.append(T+[0]*(k-1-len(T)))
   f,g=Ts
   return det([[0]*i+f+[0]*(2-i) for i in range(3)]
            + [[0]*i+g+[0]*(1-i) for i in range(2)])
  infinite=early_head_res(P1)
  assert infinite
  ts=list(range(6))
  early=interp(ts,[early_head_res(ad(P,sc(P1,t))) for t in ts])
  assert early_head_res(ad(P,sc(P1,6)))==ev(early,6)
  assert len(early)==6 and early[-1]==infinite
  first=[ev(P,1-a),ev(P1,1-a)]
  assert first[1]
  cubic,rr=div(early,mul(first,first))
  assert not rr and len(cubic)==4
  derivative=[i*c for i,c in enumerate(cubic)][1:]
  sr=resultant(cubic,derivative)
  assert sr and gcd(cubic,derivative)==[1]
  cubic_products=[u*v%p for u,v in zip(cubic_products,[infinite,cubic[-1],sr])]
  n+=1
 assert n==720 and allprod==EXPECTED[p] and cubic_products==CUBIC[p], (p,n,allprod,cubic_products)
 print(p,n,"no-head degree-drop and leading products:",*allprod)
 print(p,n,"early-head infinity / saturated cubic / squarefree products:",*cubic_products)

if __name__=="__main__":
 for p in ROOTS:
  run(p)
