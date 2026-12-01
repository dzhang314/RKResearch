#!/usr/bin/env python3
"""Exact monic-tower norms for the genuine third proper read, no raw node reduction."""
from fractions import Fraction
from hashlib import sha256
from math import isqrt, prod
from os import environ, pathsep
from pathlib import Path
from runpy import run_path

here=Path(__file__).resolve().parent
base="dirk14-m6-corefree-fixed-quintic-seven-head-chronology"
pindir=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
roots=(Path(x).resolve() for x in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
root=next((folder/base for folder in roots if (folder/base/"SHA256SUMS").is_file()
           and sha256((folder/base/"SHA256SUMS").read_bytes()).hexdigest()==pindir[base]),None)
assert root is not None
arithmetic_digest=next(h for h,f in (line.split(maxsplit=1) for line in (root/"SHA256SUMS").read_text().splitlines())
                       if f.removeprefix("*")=="replay.py")
assert sha256((root/"replay.py").read_bytes()).hexdigest()==arithmetic_digest
s=run_path(str(root/"replay.py"))

class FF:
 def __init__(self,p): self.p=p;self.dim=1
 def i(self,x):return x%self.p
 def a(self,x,y):return (x+y)%self.p
 def b(self,x):return -x%self.p
 def m(self,x,y):return x*y%self.p
 def flat(self,x):return [x]
 def basis(self):return [1]
class Ext:
 def __init__(self,A,f):
  self.parent=A; self.f=f;self.n=len(f)-1;self.dim=self.n*A.dim
  assert f[-1]==A.i(1)
 def lift(self,x):return (x,)+(self.parent.i(0),)*(self.n-1)
 def i(self,x):return self.lift(self.parent.i(x))
 def a(self,x,y):return tuple(self.parent.a(a,b) for a,b in zip(x,y))
 def b(self,x):return tuple(self.parent.b(a) for a in x)
 def m(self,x,y):
  A=self.parent;n=self.n; a=A.a;b=A.b;m=A.m
  ans=[A.i(0) for _ in range(2*n-1)]
  for j,u in enumerate(x):
   for k,v in enumerate(y):
    ans[j+k]=a(ans[j+k],m(u,v))
  for k in range(2*n-2,n-1,-1):
   for j,c in enumerate(self.f[:-1]):
    ans[k-n+j]=a(ans[k-n+j],b(m(ans[k],c)))
  return tuple(ans[:n])
 def var(self):return (self.parent.i(0),self.parent.i(1))+(self.parent.i(0),)*(self.n-2)
 def flat(self,x):return [y for z in x for y in self.parent.flat(z)]
 def basis(self):
  A=self.parent
  return [tuple(b if j==i else A.i(0) for j in range(self.n)) for i in range(self.n) for b in A.basis()]
class E:
 def __init__(self,A,v):self.A=A;self.v=v
 def __add__(self,a):
  if isinstance(a,int):a=E(self.A,self.A.i(a))
  assert self.A is a.A
  return E(self.A,self.A.a(self.v,a.v))
 __radd__=__add__
 def __neg__(self):return E(self.A,self.A.b(self.v))
 def __sub__(self,a):return self+-a
 def __rsub__(self,a):return a+-self
 def __mul__(self,a):
  if isinstance(a,int):a=E(self.A,self.A.i(a))
  assert self.A is a.A
  return E(self.A,self.A.m(self.v,a.v))
 __rmul__=__mul__
 def __pow__(self,k):
  r=E(self.A,self.A.i(1))
  for _ in range(k):r=r*self
  return r
 def lift(self,A):
  assert self.A is A.parent
  return E(A,A.lift(self.v))
 def cols(self):return [self.A.flat(self.A.m(self.v,z)) for z in self.A.basis()]
def ev(f,t):
 r=0
 for c in reversed(f):r=r*t+c
 return r
def quotient(f,t):
 r=[f[-1]]
 for a in f[-2:0:-1]:r.append(a+t*r[-1])
 return list(reversed(r))
def profiles(A,rs,a):
 P=A.hull(r for r in rs if r!=a)
 v=[r for r in rs if r!=a]
 T=[A.J(A.mul([0,1],P),r) for r in v]
 F=s['models'](A,rs,a)[1]
 Fs=[A.ev(F,r) for r in v]
 assert all(Fs) and all(T)
 H=A.interp(v,[A.div(t,f) for t,f in zip(T,Fs)])
 assert H[4] != 0
 return P,F,H,A.scale(A.div(1,H[4]),H),T,Fs

def test(p,rs,a):
 A=s['Arithmetic'](p)
 data=profiles(A,rs,a)
 data_Q=profiles(s['Arithmetic'](),rs,a)
 assert data==tuple([red(z,p) for z in xs] for xs in data_Q)
 P,_,H,f,_,_=data
 A0=FF(p); Ax=Ext(A0,f); x0=E(Ax,Ax.var())
 f1=quotient([E(Ax,Ax.i(j)) for j in f],x0)
 Ay=Ext(Ax,[r.v for r in f1])
 x,y=x0.lift(Ay),E(Ay,Ay.var())
 r,t=x,y
 Pr,Pt=ev(P,r),ev(P,t)
 # extra ghost third: first two proper numerics r,t are both regular heads
 def un(q,x,y):return 3*q**4-4*(x+y)*q**3+6*x*y*q**2
 eb=Pr*un(t,r,t)-Pt*un(r,r,t)
 # extra ghost in either first-two slot: coefficients in its clock s
 E0=Pr*(3*t**4-4*r*t**3)-Pt*(-r**4)
 E1=Pr*(-4*t**3+6*r*t**2)-Pt*(2*r**3)
 Z2=t+r; Z1=-4*t*r+r*r; Z0=t*r*r
 ea=Z2*E0**2-Z1*E0*E1+Z0*E1**2
 f2=quotient([z.lift(Ay) for z in f1],y)
 Az=Ext(Ay,[r.v for r in f2]);x,y=x.lift(Az),y.lift(Az);z=E(Az,Az.var())
 e3=z*(x*x+y*y-4*x*y)+x*y*(x+y)
 mats=[e.cols() for e in (ea,eb,e3)]
 dims=[12,12,24]
 assert [len(m) for m in mats]==dims
 assert [A.rank(m,n) for m,n in zip(mats,dims)]==dims
 dets=[det_bareiss(cols)%p for cols in mats]
 assert all(dets)
 return H,dets

def red(value,p):
 x=Fraction(value)
 assert x.denominator%p
 return (x.numerator*pow(x.denominator,-1,p))%p

def det_bareiss(cols):
 n=len(cols)
 M=[[int(col[i]) for col in cols] for i in range(n)]
 previous,sign=1,1
 for k in range(n-1):
  i=next((i for i in range(k,n) if M[i][k]!=0),None)
  if i is None:
   return 0
  if i!=k:
   M[i],M[k]=M[k],M[i]
   sign=-sign
  pivot=M[k][k]
  for i in range(k+1,n):
   for j in range(k+1,n):
    M[i][j],rem=divmod(pivot*M[i][j]-M[i][k]*M[k][j],previous)
    assert rem==0
   M[i][k]=0
  previous=pivot
 return sign*M[-1][-1]

def main():
 for p in s['PLACES']:
  assert all(p%d for d in range(2,isqrt(p)+1)) and 429%p
  A=s['Arithmetic'](p)
  rs=tuple(r for r in range(p) if A.ev(s['D'],r)==0)
  assert len(rs)==6 and 0 not in rs and 1 not in rs
  assert A.scale(429,A.hull(rs))==[d%p for d in s['D']]
  rows=[]
  for a in rs:
   H,dets=test(p,rs,a)
   rows.append(dets)
   print(f"{p} omitted {a}: H leading={H[4]} norms (early extra,late extra,all regular)={dets}")
  print(f"{p}: six assignments each max rank (12,12,24); products {[prod(x)%p for x in zip(*rows)]}")
print("Monic ordered-pair and ordered-triple arithmetic with Gaussian rank & integer Bareiss determinant.")
if __name__=='__main__':
 main()
