"""Compact exact Q(q)[z]/(z^3-6z^2+3z+4), with q an irreducible of degree eight."""
from base import D8,C3,P,gr_nf_ctx
from flint import fmpq as QQ
from fractions import Fraction
G=gr_nf_ctx.new(P(D8));o,e=G(0),G(1)
class F:
 __slots__=('c',)
 def __init__(self,x=0):
  if isinstance(x,F):self.c=x.c
  elif isinstance(x,(tuple,list)):self.c=tuple(x)
  else:self.c=(x if isinstance(x,type(o))else G(x),o,o)
 def __add__(self,v):
  if isinstance(v,int):return F((self.c[0]+v,self.c[1],self.c[2]))
  if not isinstance(v,F):v=F(v)
  return F(tuple(a+b for a,b in zip(self.c,v.c)))
 __radd__=__add__
 def __neg__(self):return F(tuple(-a for a in self.c))
 def __sub__(self,v):return self+-v
 def __rsub__(self,v):return -self+v
 def __mul__(self,v):
  if isinstance(v,int):return F(tuple(a*v for a in self.c))
  if not isinstance(v,F):v=F(v)
  a,b,c=self.c;d,g,h=v.c
  if g.is_zero() and h.is_zero():return F((a*d,b*d,c*d))
  if b.is_zero() and c.is_zero():return F((a*d,a*g,a*h))
  m3=b*h+c*g;m4=c*h;return F((a*d-4*m3-24*m4,a*g+b*d-3*m3-22*m4,a*h+b*g+c*d+6*m3+33*m4))
 __rmul__=__mul__
 def inv(self):
  a,b,c=self.c
  if b.is_zero() and c.is_zero():return F(e/a)
  x,y,z=a-3*c,-3*b-22*c,b+6*c;t=a+6*b+33*c
  a0=x*t-y*z;a1=y*c-b*t;a2=b*z-c*x;m=e/(a*a0-4*c*a1+(-4*b-24*c)*a2);return F((a0*m,a1*m,a2*m))
 def __truediv__(self,v):
  if isinstance(v,int):return F(tuple(x/v for x in self.c))
  return self*F(v).inv()
 def __rtruediv__(self,v):return self.inv()*v
 def __pow__(self,n):
  if n<0:return self.inv()**(-n)
  a=F(1);b=self
  while n:
   if n%2:a=a*b
   n//=2
   if n:b=b*b
  return a
 def is_zero(self):return all(t.is_zero()for t in self.c)
 def __eq__(self,b):return (self-b).is_zero()
 def __repr__(self):return '['+','.join(repr(a)for a in self.c)+']'
q=F(G.gen());z=F([o,e,o])
def pol(s):
 s=s.replace(' ','').strip('()').replace('-','+-');a=[QQ(0)]*8
 for term in s.split('+'):
  if not term:continue
  if 'a'in term:
   c,_,r=term.partition('a');c=c.rstrip('*');c='-1'if c=='-'else ('1'if not c else c);j=int(r[1:])if r else 1
  else:c,j=term,0
  fr=Fraction(c);a[j]=QQ(fr.numerator,fr.denominator)
 return P(a)
def encode(a):
 out=[]
 for t in a.c:
  p=pol(repr(t));out.append([int(p.denom())]+[int(x)for x in p.numer()])
 return out
def decode(data):
 a=[]
 for arr in data:
  den,*co=arr;f=o
  for n in reversed(co):f=f*G.gen()+G(n)
  a.append(f/G(den))
 return F(a)
