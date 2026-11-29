from fractions import Fraction as Q
from math import gcd,lcm
from functools import cache

# Ascending non-monic defining polynomial for theta; use monic generator alpha=LC*theta.
def init(p):
 global P,LC,D,F,T
 P=tuple(p);D=len(P)-1;LC=P[-1];F=tuple(P[i]*LC**(D-i-1)for i in range(D))+(1,)
 T=[tuple(int(j==i)for j in range(D))for i in range(D)]
 for d in range(D,2*D-1):
  z=T[-1];T.append(tuple((z[i-1]if i else 0)-z[-1]*F[i]for i in range(D)))
def make(a,b=1):
 if b<0:a=tuple(-v for v in a);b=-b
 if b!=1:
  g=gcd(b,*a)
  if g>1:a=tuple(v//g for v in a);b//=g
 r=object.__new__(N);r.a=tuple(a);r.b=b;return r
class N:
 __slots__=('a','b')
 def __new__(cls,x=0):
  if isinstance(x,N):return x
  x=Q(x);return make((x.numerator,)+(0,)*(D-1),x.denominator)
 def __bool__(self):return any(self.a)
 def __hash__(self):return hash((self.a,self.b))
 def __repr__(self):return '['+','.join(str(Q(a*LC**i,self.b))for i,a in enumerate(self.a))+']'
 def __eq__(self,x):
  try:x=N(x)
  except (ValueError,TypeError):return False
  return self.b==x.b and self.a==x.a
 def __neg__(self):return make(tuple(-x for x in self.a),self.b)
 def __add__(self,o):
  o=N(o)
  if not o:return self
  if not self:return o
  g=gcd(self.b,o.b);u=o.b//g;v=self.b//g
  return make(tuple(u*a+v*b for a,b in zip(self.a,o.a)),self.b*u)
 __radd__=__add__
 def __sub__(self,o):return self+-N(o)
 def __rsub__(self,o):return N(o)+-self
 def __mul__(self,o):
  o=N(o)
  if not self or not o:return N(0)
  if not any(o.a[1:]):return make(tuple(x*o.a[0] for x in self.a),self.b*o.b)
  if not any(self.a[1:]):return o*self
  raw=[0]*(2*D-1)
  for i,a in enumerate(self.a):
   if a:
    for j,b in enumerate(o.a):
     if b:raw[i+j]+=a*b
  z=raw[:D]
  for i in range(D,len(raw)):
   if raw[i]:
    for j,h in enumerate(T[i]):
     if h:z[j]+=raw[i]*h
  return make(z,self.b*o.b)
 __rmul__=__mul__
 def __pow__(self,k):
  if k<0:return self.inv()**(-k)
  y=N(1);x=self
  while k:
   if k&1:y=y*x
   k//=2
   if k:x=x*x
  return y
 @cache
 def inv(self):
  if not any(self.a[1:]):return N(Q(self.b,self.a[0]))
  import sympy as sy
  x=sy.Symbol('x')
  def p(coeffs):return sy.Poly.from_list(list(reversed(coeffs)),gens=x,domain=sy.QQ)
  f=sy.invert(p(self.a),p(F))*self.b
  cs=[Q(z)for z in reversed(f.all_coeffs())];cs+=[Q(0)]*(D-len(cs));b=lcm(*(q.denominator for q in cs))
  r=make([int(q*b)for q in cs],b);assert self*r==1;return r
 def __truediv__(self,o):return self*N(o).inv()
 def __rtruediv__(self,o):return N(o)*self.inv()
 def serialize(self):return [str(Q(a*LC**i,self.b))for i,a in enumerate(self.a)]
