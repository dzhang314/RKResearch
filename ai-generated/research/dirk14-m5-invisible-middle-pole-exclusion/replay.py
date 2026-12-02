#!/usr/bin/env python3
"""Exact split-root saturation and matched mixed-primitive contact."""
from math import prod,comb,isqrt
from itertools import permutations
D=[1,-27,225,-825,1485,-1287,429]
G=[0]+D
ROOTS={202751:[8122,39185,86172,116580,163567,194630],
       202987:[9318,19286,22445,180543,183702,193670]}
RESULTS={202751:[54321,199594,120483,101653],
         202987:[14759,21550,56030,125090]}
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
 n=0; resout=[1]*4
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
  assert P[-1] and P1[-1] and all(ev(P,x) for x in roots+[0])
  assert all(sum(u*v for u,v in zip(r,P))%p==0 for r in fs)
  assert all(sum(u*v for u,v in zip(fs[k],P1))%p==0 for k in (0,2,3))
  def ts(B):
   vals=[]
   for j in (4,5):
    X=A[:j]; f=hull([0]+list(X)); vs=[J(f,x)*W[x]*ev(B,1-x)%p for x in X]
    T=interp(X,vs)
    assert len(T)<=j-1 and all(ev(T,x)==v for x,v in zip(X,vs))
    vals.append(T+[0]*(j-1-len(T)))
   return vals
  def rs(B):
   f,g=ts(B)
   return det([[0]*i+f+[0]*(2-i) for i in range(3)]+[[0]*i+g+[0]*(1-i) for i in range(2)])
  def div(a,b):
   a,b=tr(a),tr(b);q=[0]*max(0,len(a)-len(b)+1);i0=inv(b[-1])
   while len(a)>=len(b):
    j=len(a)-len(b);q[j]=a[-1]*i0%p;a=sub(a,[0]*j+sc(b,q[j]))
   return tr(q),a
  def prodpoly(fs):
   f=[1]
   for g in fs:f=mul(f,g)
   return f
  def pwr(poly,m):
   z=[1]
   for i in range(m):z=mul(z,poly)
   return z
  tvals=list(range(6))
  Ares=interp(tvals,[rs(ad(P,sc(P1,t))) for t in tvals])
  assert rs(ad(P,sc(P1,6)))==ev(Ares,6)
  assert len(Ares)==6 and Ares[-1]==rs(P1) and Ares[-1]
  sat=[ev(P,1-a),ev(P1,1-a)]
  assert sat[1]
  cubic,rr=div(Ares,pwr(sat,2))
  assert not rr and len(cubic)==4
  X=A[:4]
  Vlin=[[W[x]*ev(v,1-x)%p for v in (P,P1)] for x in X]
  an=[]; bn=[]
  for i,x in enumerate(X):
   ci=hull(z for z in X if z!=x)
   anchored=sc([0]+ci,inv(x*ev(ci,x)))
   bj=[]
   for j,y in enumerate(X):
    denom=prod((y-z)%p for z in X if y!=z)
    bj=ad(bj,sc(Vlin[j],J(anchored,y)*inv(denom)))
   weight=mul(bj,prodpoly(v for j,v in enumerate(Vlin) if i!=j))
   an=ad(an,sc(weight,x))
   bn=ad(bn,weight)
  vals=[]
  for i,(f,g) in enumerate(zip(ts(P),ts(P1))):
   k=i+2
   H=[]
   for j in range(k+1):
    H=ad(H,mul([f[j],g[j]],mul(pwr(an,j),pwr(bn,k-j))))
   vals.append(H)
  c,d=A[2:4]
  fc=[ev(P,1-c),ev(P1,1-c)]
  fd=[ev(P,1-d),ev(P1,1-d)]
  assert fc[1] and fd[1] and gcd(fc,fd)==[1]
  assert gcd(fc,sat)==[1] and gcd(fd,sat)==[1]
  l,remd=div(cubic,mul(fc,fd))
  assert not remd and len(l)==2
  val=ev(vals[0], -l[0]*inv(l[1])%p)
  r2=resultant(l,vals[0])
  r3=resultant(l,vals[1])
  assert val and r2 and r3
  resout=[u*v%p for u,v in zip(resout,[l[-1],r2,r3,val])]
  assert [len(w) for w in vals]==[10,14]
  n+=1
 assert n==720 and resout==RESULTS[p], (p,n,resout)
 print(p,n,'linear lead, quadratic resultant, cubic resultant, evaluation:',*resout)

if __name__=='__main__':
 for p in ROOTS:
  run(p)
