"""Small checked primitive characteristic-zero field presentation; all values are exact."""
from flint import fmpq, fmpq_poly as Q
class Field:
 def __init__(self,h):
  self.h=Q([fmpq(str(x))for x in h]);n=self.h.degree()
  if n<1:raise ValueError('number field requires positive-degree irreducible polynomial')
  self.h/=self.h[n];fs=self.h.factor()[1]
  if len(fs)!=1 or fs[0][1]!=1 or fs[0][0].degree()!=n:raise ValueError('reducible number-field polynomial')
 def __call__(self,x=0):
  if isinstance(x,Element):
   if x.R is not self:raise ValueError('field mismatch')
   return x
  if isinstance(x,(tuple,list)):x=Q([fmpq(str(v)) for v in x])
  elif isinstance(x,(int,str)):x=Q([fmpq(str(x))])
  return Element(self,x%self.h)
class Element:
 def __init__(self,K,x):self.R=K;self.x=x
 def is_zero(self):return self.x.is_zero()
 def unit(self):return not self.is_zero()
 def __bool__(self):return self.unit()
 def __eq__(self,y):return self.x==self.R(y).x
 def __neg__(self):return self.R(-self.x)
 def __add__(self,y):return self.R(self.x+self.R(y).x)
 __radd__=__add__
 def __sub__(self,y):return self.R(self.x-self.R(y).x)
 def __rsub__(self,y):return self.R(y)-self
 def __mul__(self,y):return self.R(self.x*self.R(y).x)
 __rmul__=__mul__
 def __truediv__(self,y):
  y=self.R(y)
  if not y:raise ZeroDivisionError
  t,a,b=y.x.xgcd(self.R.h)
  assert t.is_one();return self.R(self.x*a)
 def __rtruediv__(self,y):return self.R(y)/self
 def __pow__(self,k):
  if k<0:return (1/self)**(-k)
  a=self;b=self.R(1)
  while k:
   if k%2:b=b*a
   k//=2
   if k:a=a*a
  return b
 def encode(self):return list(map(str,self.x))
 def __repr__(self):return str(self.x)
