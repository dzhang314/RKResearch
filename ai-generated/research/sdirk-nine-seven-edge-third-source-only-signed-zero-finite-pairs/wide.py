"""Sparse original K[x,y] arithmetic over the degree-16 ordered donor field."""
from pathlib import Path
import sys,importlib.util
R=Path(__file__).resolve().parent.parent
def fetch(name,p):
 s=importlib.util.spec_from_file_location(name,p);v=importlib.util.module_from_spec(s);s.loader.exec_module(v);return v
curve=fetch('free_pair_source_tensor',R/'sdirk-nine-seven-edge-third-source-only-second-pair-curve/certify.py')
import field
nf=field.nf;O=nf(0);I=nf(1)
class Bi:
 def __init__(self,f=0):
  if isinstance(f,Bi):self.d=f.d
  elif isinstance(f,dict):self.d={k:t for k,t in f.items()if not t.is_zero()}
  else:
   t=nf(f);self.d={}if t.is_zero()else{(0,0):t}
 def __add__(self,v):
  d=self.d.copy()
  for k,a in Bi(v).d.items():d[k]=d.get(k,O)+a
  return Bi(d)
 __radd__=__add__
 def __neg__(self):return Bi({k:-a for k,a in self.d.items()})
 def __sub__(self,v):return self+-Bi(v)
 def __rsub__(self,v):return Bi(v)+(-self)
 def __mul__(self,v):
  v=Bi(v);r={}
  for (i,j),a in self.d.items():
   for (k,l),b in v.d.items():
    h=(i+k,j+l);r[h]=r.get(h,O)+a*b
  return Bi(r)
 __rmul__=__mul__
 def __pow__(self,n):
  assert n>=0;b=Bi(1);a=self
  while n:
   if n%2:b=b*a
   if n>1:a=a*a
   n//=2
  return b
 def __eq__(self,v):return not(self-Bi(v)).d
 def inverse(self):assert self.d.keys()=={(0,0)};return Bi(I/self.d[(0,0)])
 def is_zero(self):return not self.d
 def exact(self,v):
  v=Bi(v);p=self.d.copy();out={};order=lambda h:(h[1],h[0]);k,l=max(v.d,key=order);ca=I/v.d[k,l]
  while p:
   i,j=max(p,key=order);assert i>=k and j>=l;(a,b)=(i-k,j-l);coef=ca*p[i,j];out[a,b]=coef
   for (h,s),t in v.d.items():
    ix=(h+a,b+s);w=p.get(ix,O)-coef*t
    if w.is_zero():p.pop(ix,None)
    else:p[ix]=w
  ans=Bi(out);assert ans*v==self;return ans
 def deg(self,j):return max((k[j]for k in self.d),default=-1000)
 def top(self,j):
  return Bi({(i,0):v for (i,k),v in self.d.items()if k==j})
x=Bi({(1,0):I});y=Bi({(0,1):I});q=Bi(field.q);u=Bi(field.u);c=3*q
flat=lambda r:[f for w in r for v in w for f in v]
def rows():
 F,Q=curve.raw(q,u,x,y,Bi,Bi.inverse);h=curve.head(q,u,x,y,Bi,Bi.inverse);divs=[y-c]*3+[Bi(1),h['sc'],Bi(1)]
 rb=lambda A:[[f.exact(v)for f in flat(r)]for r,v in zip(A,divs)]
 return rb(F),rb(Q),h
def hashpolys(fs):
 from hashlib import sha256
 hh=sha256();n=0
 for f in fs:
  for k,v in sorted(f.d.items()):hh.update((repr(k)+':'+repr(v)+';').encode());n+=1
  hh.update(b'|')
 return n,hh.hexdigest()
def reducer(places):
 from fractions import Fraction
 from functools import lru_cache
 from flint import nmod_poly as P
 @lru_cache(None)
 def red(t):
  s=t.replace(' ','').strip('()').replace('-','+-');out=[0]*len(places)
  for z in s.split('+'):
   if not z:continue
   if 'a'in z:
    a,_,m=z.partition('a');a=a.rstrip('*');a='-1'if a=='-'else '1'if not a else a;j=1 if not m else int(m[1:])
   else:a,j=z,0
   a=Fraction(a)
   for k,(p,q,u)in enumerate(places):out[k]=(out[k]+a.numerator*pow(a.denominator,-1,p)*pow((q+u)%p,j,p))%p
  return out
 def val(f):
  ny=f.deg(1);vs=[[0]*(max(ny,-1)+1)for _ in places]
  for (i,j),a in f.d.items():
   for k,(r,(p,q,u))in enumerate(zip(red(repr(a)),places)):vs[k][j]=(vs[k][j]+r*pow(2*q,i,p))%p
  return [P(z,p)for z,(p,q,u)in zip(vs,places)]
 return val
