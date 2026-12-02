"""Exact rational intervals isolating real field generators and five strictly positive clock discriminants."""
from pathlib import Path
from fractions import Fraction as Q
import json,gzip
class Box:
 def __init__(self,a=0,b=None):
  if isinstance(a,Box):self.a,self.b=a.a,a.b
  else:self.a=Q(a);self.b=self.a if b is None else Q(b)
 def __add__(self,other):
  x=Box(other);return Box(self.a+x.a,self.b+x.b)
 __radd__=__add__
 def __neg__(self):return Box(-self.b,-self.a)
 def __sub__(self,other):return self+-Box(other)
 def __rsub__(self,other):return Box(other)+(-self)
 def __mul__(self,other):
  x=Box(other);v=[a*b for a in (self.a,self.b)for b in(x.a,x.b)];return Box(min(v),max(v))
 __rmul__=__mul__
 def inv(self):assert self.a*self.b>0;return Box(1/self.b,1/self.a)
 def __truediv__(self,other):return self*Box(other).inv()
def ev(f,x):
 y=0
 for v in reversed(f):y=x*y+v
 return y
def refine(f,a,b,n=160):
 a,b=Q(a),Q(b);v,w=ev(f,a),ev(f,b);assert v*w<0
 # The derivative test on the starting interval also ensures uniqueness.
 d=ev([i*x for i,x in enumerate(f)if i],Box(a,b));assert d.a*d.b>0
 for j in range(n):
  m=(a+b)/2;w=ev(f,m);assert w
  if w*v>0:a=m;v=w
  else:b=m
 return Box(a,b)
def vals():
 j=json.loads(gzip.decompress(Path(__file__).with_name('tableau.json.gz').read_bytes()))
 d,c=j['field'];q=refine(d,'0.13660','0.13662');z=refine(c,'1.29427','1.29430')
 def coeff(t):return ev([ev([Q(i,g[0])for i in g[1:]],q)for g in t],z)
 delta=[]
 for v in j['clock_blocks']:
  if len(v)==2:
   pp,ss=map(coeff,v);disc=ss*ss-4*pp;assert disc.a>0;delta.append(disc)
 ga=(7*q+2).inv();assert ga.a>0
 return ga,delta,coeff,j
def style(b,s=10**6):
 def floor(x):return x.numerator//x.denominator
 return [floor(b.a*s),-floor(-b.b*s)]
if __name__=='__main__':
 ga,ds,_,_=vals();print('unique real q in (0.13660,0.13662), z in (1.29427,1.29430); rational bisection steps 160 in each; outward enclosures in millionths')
 print('strict common diagonal',style(ga));print('five monic quadratic discriminants in height order',list(map(style,ds)));assert all(style(b)[0]>0 for b in ds)
