#!/usr/bin/env python3
"""Bounded exact mod-23 probe of a 69-stage origin average with free later retaps."""
from fractions import Fraction
from hashlib import sha256
import json, subprocess as sp, sys
R=sys.argv[1] if len(sys.argv)>1 else "/tmp/rk-main-recovery"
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
words=("A","AA","AAA","AAAA","AAAAA","AAAAAA","AAAAAAA","AAAAAAAA",
       "AAAAAACA","AAAAACA","AAAAACAA","AAAACA","AAAACAAA","AAAACACA",
       "AACAAAAA","AACAAACA")
assert len(words)==16 and len(set(words))==16 and max(map(len,words))==8

def equation(word):
 v_o,v_r,D=v0,w0,zero
 for letter in word:  # time order of the extension and clock operations
  if letter=='A':
   lam=(v_r[0]-v_r[i])%Q
   D=[[(x+lam*(a==b))%Q for a,x in enumerate(act(Tl,d))]for b,d in enumerate(D)]
   v_o,v_r=act(ao,v_o),act(ar,v_r)
  else:
   assert letter=='C'
   v_o,v_r,D=had(co,v_o),had(cr,v_r),[had(Cl,d)for d in D]
 return [dot(bl,t) for t in D]+[(dot(br,v_r)-dot(bo,v_o))%Q]

minor=[equation(w)for w in words]
assert minor[0][-1]==10
print('order-12 uncompensated residual mod23:',minor[0][-1])
det=1
for k in range(N+1):
 pivot=next(j for j in range(k,N+1)if minor[j][k])
 if pivot!=k:
  minor[k],minor[pivot]=minor[pivot],minor[k]
  det=-det%Q
 a=minor[k][k]
 det=det*a%Q
 ainv=pow(a,-1,Q)
 for j in range(k+1,N+1):
  t=minor[j][k]*ainv%Q
  minor[j]=[(u-t*v)%Q for u,v in zip(minor[j],minor[k],strict=True)]
assert det==15
print('sixteen-row augmented determinant mod23:',det)
