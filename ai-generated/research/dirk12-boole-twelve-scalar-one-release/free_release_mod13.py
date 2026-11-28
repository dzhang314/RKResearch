from fractions import Fraction as Q
from itertools import permutations
from functools import cache
from pathlib import Path
from math import prod,isqrt
from collections import Counter
from sys import argv
import json
from mesh_base import poly
def integ(v):return sum(q/Q(i+1) for i,q in enumerate(v))
def mod(x,p):return x.numerator*pow(x.denominator,-1,p)%p
def af(A,b,n,p):
 R=[list(x)+[y] for x,y in zip(A,b,strict=True)]
 piv=[];i=0
 for k in range(n):
  v=next((v for v in range(i,len(R)) if R[v][k]),None)
  if v is None:continue
  R[i],R[v]=R[v],R[i];u=pow(R[i][k],-1,p)
  R[i]=[u*x%p for x in R[i]]
  for v in range(len(R)):
   if v!=i and R[v][k]:
    u=R[v][k];R[v]=[(a-u*b)%p for a,b in zip(R[v],R[i],strict=True)]
  piv.append(k);i+=1
 if any(q[-1] for q in R[i:]):return None
 V=[0]*n;K=[]
 for j,k in enumerate(piv):V[k]=R[j][-1]
 for k in range(n):
  if k in piv:continue
  w=[0]*n;w[k]=1
  for j,v in enumerate(piv):w[v]=-R[j][k]%p
  K.append(w)
 return V,K
def dot(a,b):return sum(a*b for a,b in zip(a,b,strict=True))
@cache
def data(U,p):
 I=mod(integ(poly(U)),p);X=tuple(mod(x,p)for x in U)
 if I==0 or len(set(X))<len(X):return None
 out={}
 for z,i in zip(U,X,strict=True):
  P=poly(v for v in U if v!=z)
  out[i]=(mod(integ([Q(0)]+P),p),mod(integ(P),p),mod(prod(z-v for v in U if v!=z),p))
 return I,out
def evaluate(U,early,q2trap,t,p,copies):
 I,out=data(U,p);W={}
 for z,(a,b,s) in out.items():W[z]=(a-t*b)*pow((z-t)*s%p,-1,p)%p
 W[t]=I*pow(prod(t-v for v in out)%p,-1,p)%p
 X=[*out,t];Y=[x for x in X if x not in (0,1)]
 g={z:pow(z*prod(z-v for v in Y if z!=v)%p,-1,p)for z in Y}
 a,b,r=early;i2=pow(2,-1,p);i3=pow(3,-1,p);i4=i2*i2%p;i5=pow(5,-1,p);i6=i2*i3%p
 g1=W[a]*pow(1-a,3,p)*i6*pow(g[a],-1,p)%p
 h2=pow(1-b,3,p) if q2trap else ((1-b)*(1-a)**2)%p
 g2=W[b]*h2*i6*pow(g[b],-1,p)%p
 B=(g2-g1)*pow((b-a)%p,-1,p)%p;A=(g1-B*a)%p
 G={x:(A+B*x)*g[x]%p for x in Y};G[1]=0
 Q={z:[W[z]*pow(1-z,i,p)%p for i in range(6)]for z in (*Y,1)}
 E={z:z*G[z]%p for z in G}
 @cache
 def row(V):
  x=V[-1];h=1-x;n=len(V);T=Q[x];g=G[x]
  S=[[Q[y][i]for y in V]for i in range(4)]+[[G[y]for y in V]]
  B=[T[1],T[2]*i2%p,(T[3]*i3+g)%p,(T[4]*i4+3*h*g*i2)%p,h*g*i2%p]
  q=af(S,B,n,p)
  if q is None:return None
  a,ker=q;u=[Q[x][4]for x in V];v=[E[x]for x in V]
  return ((dot(a,u)-T[5]*i5)%p,dot(a,v)%p),[(dot(z,u)%p,dot(z,v)%p)for z in ker]
 for j in range(1,5):
  if row((1,*early)[:j]) is None:return False
 for tail in permutations([z for z in Y if z not in (*copies,*early)]):
  X=(1,*early,*tail); R=[]
  for i in range(1,len(X)+1):
   q=row(X[:i])
   if q is None:break
   R.append(q)
  else:
   f={z:z*prod(z-x for x in copies)%p for z in X}
   mat=[];rhs=[];width=[(x,u)for x,(a,ker)in zip(X,R,strict=True)for u in ker]
   for k in range(3):
    for l in range(2):
     rhs.append(-sum(pow(x,k,p)*f[x]*a[l]for x,(a,K)in zip(X,R,strict=True))%p)
     mat.append([pow(x,k,p)*f[x]*u[l]%p for x,u in width])
   if af(mat,rhs,len(width),p) is not None:return True
 return False
S=json.load(open(argv[1]));x=json.load(open(argv[2]))
A={Q(0),*map(Q,x['x'])};copies=(Q(2,3),Q(1,2),Q(1,3))
assert len(S)==32
good=0
for k,(take,lab,mode) in enumerate(S):
 p=13; U=tuple(sorted(A-set(map(Q,take))))
 q=data(U,p)
 assert q is not None and len(q[1])==11, (k,U)
 I,out=q;assert I!=0
 C=tuple(mod(v,p) for v in copies)
 residues=[t for t in range(p) if t not in out];assert len(residues)==2
 for t in residues:
  v=tuple(t if x is None else mod(Q(x),p) for x in lab)
  assert not evaluate(U,v,mode,t,p,C), (k,t,take,lab)
  good+=1
 print(k,'excluded at 13:',take,lab,'trapezoidal second',mode,'moving residues',residues)
assert good==64
print('all 32 free families excluded over the factorial localization, 64 moving residues')
