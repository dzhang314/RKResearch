from anchors import *
import time,sys
from flint import fmpq_poly as QP
from fractions import Fraction
class RF:
 __slots__=['p','q']
 def __init__(s,p=0,q=None):
  if isinstance(p,RF):s.p,s.q=p.p,p.q;return
  if not isinstance(p,QP):p=QP([fmpq(p.numerator,p.denominator)if isinstance(p,Fraction)else p])
  if q is None:q=QP([1])
  gg=p.gcd(q);p=p//gg;q=q//gg;lc=q[q.degree()];s.p=p/lc;s.q=q/lc
 def __neg__(s):return RF(-s.p,s.q)
 def __add__(a,b):
  if not isinstance(b,(RF,int,Fraction)):return NotImplemented
  b=RF(b);return RF(a.p*b.q+b.p*a.q,a.q*b.q)
 __radd__=__add__
 def __sub__(a,b):return a+(-b)
 def __rsub__(a,b):return -a+b
 def __mul__(a,b):
  if not isinstance(b,(RF,int,Fraction)):return NotImplemented
  b=RF(b);return RF(a.p*b.p,a.q*b.q)
 __rmul__=__mul__
 def inv(s):return RF(s.q,s.p)
 def __truediv__(a,b):return a*RF(b).inv()
 def __rtruediv__(a,b):return a.inv()*b
 def __pow__(a,n):return RF(a.p**n,a.q**n)if n>=0 else a.inv()**(-n)
 def __bool__(a):return bool(a.p)
 def __eq__(a,b):return isinstance(b,(RF,int,Fraction))and not bool(a-b)
class CY:
 __slots__=['v']
 def __init__(s,v=0):
  if isinstance(v,CY):s.v=v.v
  elif isinstance(v,(list,tuple)):s.v=list(v)
  else:s.v=[RF(v),RF(0),RF(0)]
 def __neg__(s):return CY([-a for a in s.v])
 def __add__(a,b):
  if not isinstance(b,(CY,RF,int,Fraction)):return NotImplemented
  b=CY(b);return CY([i+j for i,j in zip(a.v,b.v)])
 __radd__=__add__
 def __sub__(a,b):return a+(-b)
 def __rsub__(a,b):return -a+b
 def __mul__(a,b):
  if not isinstance(b,(CY,RF,int,Fraction)):return NotImplemented
  b=CY(b);p=mul(a.v,b.v);c=[Fraction(5136,4875),Fraction(-9007,4875),Fraction(9546,4875)]
  for i in [4,3]:
   for j in range(3):p[i-3+j]+=p[i]*c[j]
  return CY(p[:3])
 __rmul__=__mul__
 def inv(a):
  u,v,w=a.v
  # inverse of multiplication by a: first column cofactors.
  y=CY([RF(0),RF(1),RF(0)]);x=a*y;z=x*y
  b=x.v[1]*z.v[2]-x.v[2]*z.v[1];c=z.v[1]*w-z.v[2]*v;d=v*x.v[2]-w*x.v[1];det=u*b+x.v[0]*c+z.v[0]*d
  return CY([b/det,c/det,d/det])
 def __truediv__(a,b):return a*CY(b).inv()
 def __rtruediv__(a,b):return a.inv()*b
 def __pow__(a,n):
  if n<0:return a.inv()**(-n)
  v=CY(1)
  while n:
   if n&1:v=v*a
   a=a*a;n>>=1
  return v
 def __bool__(a):return any(bool(x)for x in a.v)
 def __eq__(a,b):return isinstance(b,(CY,RF,int,Fraction))and a.v==CY(b).v
# Build the same actual donor equations, only allow variable fourth rough abscissa.
from twovarcore import qdata as vdata
def giant():
 y=CY([RF(),RF(1),RF()]);a=CY(RF(QP([0,1])));k,b,c=vdata(y,only=True,t4=a);E=ext(CY,-k/c,-b/c);z=E(0,1);d=vdata(E(y),z,t4=E(a))
 for j in range(2,49):
  one0=fifth(d,E(j));assert not one0['disc'] and not one0['hw'][1]and not one0['hp'][2]
 print('identity in the variable fourth clock: 47 exact fifth-clock evaluations in the cubic and quadratic tower over Q(a); discriminant degree <=46')
if __name__=='__main__':giant()
