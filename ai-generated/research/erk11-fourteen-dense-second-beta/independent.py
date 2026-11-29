#!/usr/bin/env python3
"""Independent integer quotient-ring replay with leaf-growth, root isolation and field checks."""
import json
from fractions import Fraction as Q
from math import prod,lcm,factorial
from functools import cache
from pathlib import Path
PTH=Path(__file__).with_name('literal.json');data=json.loads(PTH.read_text());P=data['theta_minpoly_ascending'];d=len(P)-1;L=P[-1]
assert d==9 and L>0
# Irreducibility over Q follows from this full-degree irreducible reduction.
mod=23
def trim(v):
 v=[x%mod for x in v]
 while v and not v[-1]:v.pop()
 return v
def rem(p,g):
 v=trim(p);g=trim(g);a=pow(g[-1],-1,mod)
 while len(v)>=len(g):
  s=len(v)-len(g);k=a*v[-1]%mod
  for i in range(len(g)):v[s+i]-=k*g[i]
  v=trim(v)
 return v
def gcdp(p,q):return gcdp(q,rem(p,q))if q else trim(p)
def mm(a,b):
 if not a or not b:return []
 z=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):z[i+j]+=x*y
 return rem(z,P)
def pp(a,m):
 r=[1]
 while m:
  if m&1:r=mm(r,a)
  m//=2;a=mm(a,a)
 return r
assert len(trim(P))==10
s=pp([0,1],mod**3);s += [0]*max(0,2-len(s));s[1]-=1
assert pp([0,1],mod**9)==[0,1] and len(gcdp(P,s))==1
def evalp(p,x):return sum(q*x**i for i,q in enumerate(p))
brackets=[(Q(136,100),Q(137,100)),(Q(232,100),Q(233,100)),(Q(1218,100),Q(1219,100))]
for l,r in brackets:assert evalp(P,l)*evalp(P,r)<0
# Simple exact rational Sturm sign count for all real embeddings.
def tq(a):
 a=list(a)
 while a and not a[-1]:a.pop()
 return a
def rq(a,b):
 a=tq(a);b=tq(b)
 while len(a)>=len(b):
  k=a[-1]/b[-1];s=len(a)-len(b)
  for i,x in enumerate(b):a[s+i]-=k*x
  a=tq(a)
 return a
st=[list(map(Q,P)),[Q(j*a)for j,a in enumerate(P)if j]]
while len(st[-1])>1:st.append([-a for a in rq(st[-2],st[-1])])
def changes(x):
 signs=[(q[-1]>0)^bool(x<0 and (len(q)-1)%2)for q in st]
 return sum(a!=b for a,b in zip(signs,signs[1:]))
assert changes(-1)-changes(1)==3
# alpha=L theta has this monic integral defining polynomial.
H=[P[i]*L**(d-i-1)for i in range(d)]+[1];Z=(0,)*d;O=(1,)+(0,)*(d-1)
def decode(v):return tuple(Q(a)/L**i for i,a in enumerate(v))
A=[[decode(v)for v in r]for r in data['A']];W=[decode(v)for v in data['b']]
DD=lcm(*(z.denominator for row in A+[W]for v in row for z in v))
def integer(v):return tuple(int(DD*z)for z in v)
A=[[integer(v)for v in r]for r in A];W=list(map(integer,W));assert [len(r)for r in A]==list(range(14))and len(set(map(tuple,A)))==14
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def mul(a,b):
 if a==Z or b==Z:return Z
 if a==O:return b
 if b==O:return a
 if not any(a[1:]):return tuple(a[0]*x for x in b)
 if not any(b[1:]):return tuple(b[0]*x for x in a)
 v=[0]*(2*d-1)
 for i,x in enumerate(a):
  if x:
   for j,y in enumerate(b):
    if y:v[i+j]+=x*y
 for k in range(len(v)-1,d-1,-1):
  if v[k]:
   c=v[k]
   for j in range(d):v[k-d+j]-=c*H[j]
 return tuple(v[:d])
def dot(a,b):
 v=Z
 for u,w in zip(a,b):v=add(v,mul(u,w))
 return v
@cache
def grow(t):
 u={tuple(sorted((*t,())))}
 for i,c in enumerate(t):
  u|={tuple(sorted((*t[:i],x,*t[i+1:])))for x in grow(c)}
 return u
@cache
def n(t):return 1+sum(map(n,t))
@cache
def tf(t):return n(t)*prod(map(tf,t))
Wk=[W]
for j in range(3):
 rr=[Z]*14
 for i in range(14):
  for h,a in enumerate(A[i]):rr[h]=add(rr[h],mul(Wk[-1][i],a))
 Wk.append(rr)
for j,r in enumerate(Wk):assert all(z==Z for z in r[14-j:])
E={}
def val(t):
 row=[O]*14
 for u in t:row=[mul(a,b)for a,b in zip(row,E[u])]
 return row
layer={()};ct=[]
for s in range(1,10):
 ct.append(len(layer))
 for t in layer:
  v=val(t)
  for k,r in enumerate(Wk):
   if s+k<=9:
    z=dot(v,r);assert all(x==0 for x in z[1:]) and prod(range(s+1,s+k+3))*tf(t)*z[0]==DD**(s+k)
  if s<9:E[t]=[dot(r,v)for r in A]
 layer=set().union(*(grow(t)for t in layer))
assert ct==[1,1,2,4,9,20,48,115,286]
t=((),)*9;wgt=dot(W,val(t));assert not any(wgt[1:]);delta=Q(11*12*tf(t)*wgt[0],DD**10)-1
assert delta
print('Irreducible degree nine over Q by reduction at 23; Sturm found exactly three real embeddings in',[(str(a),str(b))for a,b in brackets])
print('Independent integral alpha quotient, strict 14 distinct physical rows, coefficient denominator bits',DD.bit_length())
print('All 486 second-Beta trees by leaf-growth, and all lower tap rows through sizes eight, seven and six:',ct)
print('Nonzero weighted size-ten bush discrepancy:',delta)
