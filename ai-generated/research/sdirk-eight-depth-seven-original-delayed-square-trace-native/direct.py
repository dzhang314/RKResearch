"""Read the complete original clock algebras and check the two new shifted-square traces."""
import argparse,ast,contextlib,gzip,hashlib,importlib.util,io,json,math,re
from fractions import Fraction
from pathlib import Path
from flint import fmpq_poly as Q

parser=argparse.ArgumentParser()
parser.add_argument('--repo',type=Path,required=True)
repo=parser.parse_args().repo
ai=repo/'ai-generated'
deps=ai/'research/sdirk-eight-depth-seven-undetected-two-donor-products'
archive=json.loads(gzip.decompress((deps/'original-witness.json.gz').read_bytes()))
spec=importlib.util.spec_from_file_location('clock_ring',ai/'research/sdirk-eight-depth-seven-source-only-impossible/clockring.py')
m=importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):
 spec.loader.exec_module(m)

def trace(unit,g,x,ig):
 def expand(fun,word,start):
  # Forward exact monomial coefficients. n is the starting rooted-tree order.
  b={start:unit}
  for op in word:
   c={}
   for n,a in b.items():
    c[n]=c.get(n,0)-a*(g if op is None else op)
    c[n+1]=c.get(n+1,0)+(a/n if op is None else a)
   b=c
  return sum((a*fun(n) for n,a in b.items()),0)
 def out(word,n=1):return expand(lambda k:unit/k,word,n)
 u=[None,None,x];v=[None]*3
 a=40320**2*out(v+[None]*4);b=40320**2*out(u+[None]*4)
 def paired(l,r,k):
  def A(n):return expand(lambda j:out([1-g]*k,n+j-1),r,1)
  return expand(A,l,1)
 return [(-ig)**k*(a*a*paired(u,u,k)-2*a*b*paired(u,v,k)+b*b*paired(v,v,k)) for k in (0,1)]

def basic(z,y):
 def add(f,h):
  return [(f[i] if i<len(f) else 0)+(h[i] if i<len(h) else 0) for i in range(max(len(f),len(h)))]
 def sc(f,s):return [s*i for i in f]
 def mul(f,h):
  q=[0]*(len(f)+len(h)-1)
  for i,a in enumerate(f):
   for j,b in enumerate(h):q[i+j]+=a*b
  return q
 def N(f,j):
  for _ in range(j):f=add([0]+[v/(i+1) for i,v in enumerate(f)],sc(f,-z))
  return f
 def I(f):return sum(v/(i+1) for i,v in enumerate(f))
 unit=[Fraction(1)]
 e=mul([-y,1],N(unit,2));v=N(unit,3)
 r=sc(add(sc(e,I(N(unit,7))),sc(v,-I(N(e,4)))),40320**2)
 rr=mul(r,r)
 return [I(rr),I(mul(rr,[1/z-1,-1/z]))]
for row in archive:
 d=row['d']
 with contextlib.redirect_stdout(io.StringIO()):
  E,P,g,x,y,_,_=m.field(d)
 def dec(c):return E(Q(c[1])/c[0],Q(c[2])/c[0])
 got=trace(E(1),g,x,g.inverse())
 assert got==list(map(dec,row['square']))
 print('degree',d,'original whole clock algebra: both shifted product traces equal both archived polynomial squares')
n=0
for a in [-7,-2,1,4,9]:
 for b in [1,3]:
  g=Fraction(a,b)
  for x in [Fraction(0),g,1-g,Fraction(4,7)]:
   assert trace(Fraction(1),g,x,1/g)==basic(g,x);n+=1
print(n,'exact rational controls including repeated clocks and negative diagonals')
