#!/usr/bin/env python3
"""Exact two-stop resultant norms for the origin-in-contrast Jacobi case."""
from flint import fmpq_poly as QP, fmpq as QQ, fmpq_mat
from math import gcd
from hashlib import sha256
x=QP([0,1]); J6=QP([1,-33,319,-1287,2431,-2145,715])
Z=(x-1)*(2*x-1)*J6/1430
def strip(n):
 n=abs(int(n));assert n
 for p in (2,3,5,7,11,13):
  while n%p==0:n//=p
 return n
gram=fmpq_mat([[QQ(1, (i+j+2)*(i+j+3)) for j in range(7)] for i in range(7)])
assert gram.det() and strip(gram.det().numerator)==strip(gram.det().denominator)==1
D=(2*x-1)*J6
assert strip(D.discriminant().numerator)==1
assert strip(D[0].numerator)==strip(D(1).numerator)==1
print('all fixed beta and Jacobi degree/discriminant guards paid')

def run(m):
 m=m/m[m.degree()]; a=x%m; z=QP([0]);one=QP([1])
 def div(u,v):
  g,vi,_=v.xgcd(m);assert g==one
  return u*vi%m
 def times(u,v):return u*v%m
 def trim(L):
  while L and not L[-1]:L.pop()
  return L
 def rem(F,G):
  o=F[:];inv=div(one,G[-1])
  while len(o)>=len(G):
   pos=len(o)-len(G);c=times(o[-1],inv)
   for i,g in enumerate(G):o[pos+i]-=times(c,g)
   trim(o)
  return o
 def mul(F,G):
  l=[z for _ in range(len(F)+len(G)-1)]
  for i,f in enumerate(F):
   for j,g in enumerate(G):l[i+j]+=times(f,g)
  return trim(l)
 def res(F,G):
  if not G:return z
  f,g=len(F)-1,len(G)-1
  if g==0:return G[0]**f%m
  R=rem(F,G)
  if not R:return z
  return times((-1)**(f*g)*G[-1]**(f-len(R)+1),res(G,R))
 def quot(F,a):
  R=[z for _ in F[1:]]; R[-1]=F[-1]
  for j in range(len(R)-2,-1,-1):R[j]=F[j+1]+times(a,R[j+1])
  assert F[0]+times(a,R[0])==z
  return R
 D=(2*x-1)*J6/1430
 f=quot([QP([c]) for c in D.coeffs()],a)
 assert len(f)==7 and f[-1]==one
 powers=[one]
 for i in range(8):powers.append(times(a,powers[-1]))
 def read(k):
  out=[z for _ in range(6)]
  for j in range(6):
   for i in range(j+1,7):
    d=i-j+k
    out[j]+=times(f[i],powers[d])*(840//d)
  return trim(out)
 def norm(q):
  assert q and strip(q.denom())==1
  n=m.resultant(q);assert strip(n.denominator)==1
  return strip(n.numerator)
 r=read(1);s=read(2)
 assert len(r)==len(s)==6
 vals=[norm(res(f,h)) for h in (r,s)]
 assert gcd(*vals)==1
 print('root degree',m.degree(),'digit sizes',[len(str(v)) for v in vals],flush=True)
 print('norm hashes',[sha256(str(v).encode()).hexdigest() for v in vals],flush=True)
 print('stripped gcd',gcd(*vals))
for tag,m in [('half',x-QQ(1,2)),('six',J6)]:
 print(tag);run(m)
