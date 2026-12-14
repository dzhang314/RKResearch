#!/usr/bin/env python3
"""Exact mod-23 minor for the complete 225-gain ERK20 retap family."""
from fractions import Fraction
from hashlib import sha256
import json, subprocess as sp, sys
R=sys.argv[1] if len(sys.argv)>1 else "."
ref='b87469f307f8cbc24cf62bb2fce74f7e6ca613fe'
p='ai-generated/research/erk-signed-reverse/order-20-factorial-70/tableau-20-factorial-70.json'
raw=sp.check_output(['git','-C',R,'show',f'{ref}:{p}'])
assert sha256(raw).hexdigest()=='172b4074ca84dc5546907eacc434780a980662b1bfaa51c99e6b43ecab2e5e44'
data=json.loads(raw)
Q=23; inv2=pow(2,-1,Q)
def q(x):
 x=Fraction(x)
 assert x.denominator % Q != 0, x
 return x.numerator*pow(x.denominator,-1,Q)%Q
def dot(u,v):return sum(a*b for a,b in zip(u,v,strict=True))%Q
def act(A,v):return [dot(r,v)for r in A]
def had(u,v):return [a*b%Q for a,b in zip(u,v,strict=True)]
def clocks(A):return [sum(r)%Q for r in A]
n=70;i=53;j=54
assert Fraction(data['b'][i])==Fraction(data['b'][j])==1
assert sum(map(Fraction,data['A'][i]))==sum(map(Fraction,data['A'][j]))==0
assert Fraction(data['A'][j][i])==1
ao=[list(map(q,r))+[0]*(n-len(r))for r in data['A']]; bo=list(map(q,data['b']))
co=clocks(ao)
def fold(u):
 return u[:i]+[(u[i]+u[j])%Q]+u[j+1:]
def pr(u):
 return u[:i]+[(u[i]+u[j])*inv2%Q]+u[j+1:]
m=69
ar=[fold(r)for r in ao[:i]]+[[(a+b)*inv2%Q for a,b in zip(fold(ao[i]),fold(ao[j]),strict=True)]]+[fold(r)for r in ao[j+1:]]
br=fold(bo)
alpha=ar[i][i]
assert alpha==inv2
ar[i][0]=(ar[i][0]+alpha)%Q
ar[i][i]=0
cr=clocks(ar)
assert cr==pr(co) and all(not any(r[k:])for k,r in enumerate(ar))
N=m-i-1
assert N==15
Tl=[r[i+1:]for r in ar[i+1:]]
Cl=cr[i+1:]; bl=br[i+1:]
# Derivative columns evaluated at later-stage input positions. For a word
# step A, H lambda^T D = 0 since lambda=e_1−e_m annihilates that support.
zero=[[0]*N for _ in range(N)]
def start(A,c):
 return [(10*a-pow(x,10,Q))%Q for a,x in zip(act(A,[pow(x,9,Q)for x in c]),c,strict=True)]
v0,w0=start(ao,co),start(ar,cr)
assert w0==pr(v0)
assert (v0[i],v0[j])==(3,0)
print('q10 old pair mod23:',v0[i],v0[j],flush=True)

# Moment screen over the complete mod-23 kernel, not characteristic-zero certification.
import numpy as np
A=np.array(ar,dtype='int64'); O=np.array(ao,dtype='int64')
c0=np.array(co,dtype='int64'); c1=np.array(cr,dtype='int64')
B0=np.array(bo,dtype='int64'); B1=np.array(br,dtype='int64')
nPref=i+1; q=Q
P=A[:nPref,:nPref]; cP=c1[:nPref]; L=A[nPref:,nPref:]; cL=c1[nPref:]; bL=B1[nPref:]
def elimination(X):
 X=np.asarray(X,dtype='int64').copy()%q; nk,nc=X.shape; piv=[]
 for j in range(nc):
  r=len(piv)
  p=np.nonzero(X[r:,j])[0]
  if len(p)==0:continue
  k=r+int(p[0]); X[[r,k]]=X[[k,r]]
  X[r] = X[r]*pow(int(X[r,j]),-1,q)%q
  # Full reduction makes the exact mod-23 annihilator straightforward.
  z=X[:,j].copy();z[r]=0
  X=(X-z[:,None]*X[r,:])%q
  piv.append(j)
  if len(piv)==nk:break
 return X[:len(piv)],piv
def span(X):return elimination(X)[0]
E=[np.ones((1,nPref),dtype='int64')]
for s in range(1,10):
 vs=[E[-1],E[-1]@P.T]
 for a in range(1,s):
  vs.append((E[a][:,None,:]*E[s-a][None,:,:]).reshape(-1,nPref))
 E.append(span(np.concatenate(vs)))
print('exact mod23 early profile ranks:',[len(v)for v in E],flush=True)

# Pay only suffix reverse word spans; no rooted trees appear below.
levels=[['']]; obs={'':bL}
for d in range(1,10):
 B=[]
 for w in levels[-1]:
  for letter in 'AC':
   W=w+letter;B.append(W)
   T=obs[W[1:]]
   obs[W]=(T@L)%q if W[0]=='A'else(T*cL)%q
 levels.append(B)

from collections import defaultdict
from math import gcd,lcm
pool=defaultdict(list)
for k in range(27,i):
 z=sum(map(Fraction,data['A'][k]))
 pool[z].append(k)
pool[Fraction(0)].append(i)
assert len(pool)==19
lam=np.zeros(nPref,dtype='int64');lam[0]=1;lam[i]=-1
same=[]
for xs in pool.values():
 for k in xs[1:]:
  z=np.zeros(nPref,dtype='int64');z[xs[0]]=1;z[k]=-1;same.append(z)
assert len(same)==8
common=list(pool)[:10]
D=[]
for x in list(pool)[10:]:
 X=common+[x]
 a=[1 for _ in X]
 for k,y in enumerate(X):
  u=Fraction(1)
  for z in X:
   if z!=y:u/=y-z
  a[k]=u
 den=lcm(*(u.denominator for u in a))
 row=[int(den*x)for x in a]; gcd0=gcd(*row);row=[x//gcd0 for x in row]
 assert all(sum(a*b**j for a,b in zip(row,X,strict=True))==0 for j in range(10))
 z=np.zeros(nPref,dtype='int64')
 for t,c0 in zip(X,row,strict=True):z[pool[t][0]]=c0%q
 D.append((x,z,[(pool[t][0]+1,c0)for t,c0 in zip(X,row,strict=True)]))
assert len(span(np.vstack(same+[a[1]for a in D])))==17
Z=[lam]+same

selected=list(map(Fraction, ('5/6','11/12','7/6','-1/4','-1/12','1/12')))
Z=np.vstack(Z+[z for x,z,_ in D if x in selected])%q
ndir=len(Z)
assert ndir==15 and not np.any(E[9]@Z.T%q)
L0=Z
Fdim=27
H0=A[:Fdim,:Fdim]; cH=c1[:Fdim]
Hdef=[np.zeros((0,Fdim),dtype='int64')]
Product=[np.zeros((0,Fdim),dtype='int64')]
for d in range(1,20):
 V=[]
 for j in range(2,d-1):
  V.append(((Hdef[j][:,None,:]*Hdef[d-j][None,:,:])%q).reshape(-1,Fdim))
 Prod=span(np.concatenate(V)) if V else np.zeros((0,Fdim),dtype='int64')
 Product.append(Prod)
 v=Hdef[-1]
 primitive=(d*(H0@np.array([pow(int(z),d-1,q)for z in cH]))-np.array([pow(int(z),d,q)for z in cH]))%q
 Hdef.append(span(np.vstack((v,v@H0.T,v*cH,primitive,Prod))))

def pk(c,d):return np.array([pow(int(x),d,q)for x in c],dtype='int64')
def qd(d): return (d*(A@pk(c1,d-1))-pk(c1,d))%q
def pad_prod(P):return np.pad(P,((0,0),(0,m-Fdim)))
F=[np.zeros((0,m),dtype='int64')]
for d in range(1,11):
 v=F[-1]
 F.append(span(np.vstack((v,v@A.T,v*c1,qd(d),pad_prod(Product[d])))))
assert all(not np.any(v[:,Fdim:])for v in F[:10])
assert all(not np.any(v@B1%q)for v in F)
# Clock quadrature is unchanged from the published literal by the average.
assert all(((d+1)*(B1@pk(c1,d))-1)%q==0 for d in range(20))
groups={10:(F[10],np.zeros((len(F[10]),ndir),dtype='int64'))}
for d in range(11,20):
 pp=pad_prod(Product[d])
 qq=(d*(L0@pk(cP,d-1)))%q
 groups[d]=(np.vstack((qd(d),pp)),np.vstack((qq,np.zeros((len(pp),ndir),dtype='int64'))))
print('complete-source seed ranks through 10:',[len(X)for X in F],flush=True)
print('complete-source block sizes',[(d,len(v))for d,(v,s)in groups.items()],flush=True)

# Word read transforms. PW advances early columns; BW charges all stages.
PW={'':np.eye(nPref,dtype='int64')}
BW={'':B1}
for level in levels[1:]:
 for W in level:
  V=PW[W[:-1]]
  PW[W]=(P@V)%q if W[-1]=='A'else(cP[:,None]*V)%q
  b=BW[W[1:]]
  BW[W]=(b@A)%q if W[0]=='A'else(b*c1)%q
LP={W:(L0@PW[W])%q for W in PW}

def affine_rows(W, d, S, theta):
 count=len(S)
 carry=theta[:,:,None]*obs[W][None,None,:]
 for idx,letter in enumerate(W):
  if letter=='A':
   r=(S[:,:nPref]@LP[W[:idx]].T)%q
   carry+=r[:,:,None]*obs[W[idx+1:]][None,None,:]
 return np.column_stack((carry.reshape(count,-1)%q, S@BW[W]%q))


# Select an original affine-row minor, retaining actual row/column indices.
cols=N*ndir+1
R=np.zeros((0,cols),dtype='int64'); piv=[]; pending=[]; info=[]
kept=[]; source_ids=[]; total=0
def row_basis(X):
 X=np.asarray(X,dtype='int64').copy()%q
 m0,n0=X.shape; ip=np.arange(m0); p=[]
 for j in range(n0):
  a=len(p); I=np.nonzero(X[a:,j])[0]
  if not len(I): continue
  k=a+int(I[0]); X[[a,k]]=X[[k,a]]; ip[[a,k]]=ip[[k,a]]
  X[a]=X[a]*pow(int(X[a,j]),-1,q)%q
  z=X[:,j].copy(); z[a]=0; X=(X-z[:,None]*X[a,:])%q
  p.append(j)
  if len(p)==m0: break
 return X[:len(p)],p,ip[:len(p)]
def flush(R,piv,pending,info):
 W0=np.concatenate(pending)
 W=(W0-W0[:,piv]@R)%q if piv else W0
 Y,yp,selected=row_basis(W)
 if yp:
  if piv:R=(R-R[:,yp]@Y)%q
  R=np.vstack((R,Y));piv=piv+yp
  kept.extend(list(W0[selected]));source_ids.extend(info[j]for j in selected)
 return R,piv,[],[]
for g in range(10,20):
 for d,(S,theta) in groups.items():
  if g<d:continue
  for W in levels[g-d]:
   x=affine_rows(W,d,S,theta)
   pending.append(x);info.extend((d,W,k) for k in range(len(x)));total+=len(x)
   if len(pending)>127:
    R,piv,pending,info=flush(R,piv,pending,info)
 if pending:R,piv,pending,info=flush(R,piv,pending,info)
 print('through order',g+1,'equations',total,'coeff/aug',len(piv)-(cols-1 in piv),len(piv),flush=True)
assert len(piv)==len(source_ids)==217 and len(set(source_ids))==217 and (cols-1) in piv
# The original emitted rows (not transformed pivots) give this square minor.
original=np.asarray(kept,dtype='int64')[:,piv]
assert original.shape==(217,217)
import hashlib
def jsonhash(x):return hashlib.sha256(json.dumps(x,separators=(',',':')).encode()).hexdigest()
ids_hash=jsonhash([source_ids,piv]); minor_hash=jsonhash(original.tolist())
assert ids_hash=='e3b41866c6813356d0ea313d2618502fb8c6ab85e80d55f7749618b186327935'
assert minor_hash=='daa4a30bc013f708fc6be0991b32c428aa860b1b6f3004aef1610c7eadc91d90'
print('selected row/column identifier SHA256',ids_hash,flush=True)
print('original minor residues SHA256',minor_hash,flush=True)
minor=original.copy();det=1
for j in range(217):
 k=j+int(np.nonzero(minor[j:,j])[0][0])
 if k!=j:
  minor[[k,j]]=minor[[j,k]];det=-det%q
 a=int(minor[j,j]);det=det*a%q
 factor=minor[j+1:,j]*pow(a,-1,q)%q
 minor[j+1:]=(minor[j+1:]-factor[:,None]*minor[j])%q
assert det==8
print('selected actual 217×217 augmented determinant mod',q,':',det,flush=True)
