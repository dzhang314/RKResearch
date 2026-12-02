"""Quadratic algebra over the supplied exact coefficient ring (no separability assumed)."""
def qclass(co,F):
 # Quadratic algebra t²=sigma t−product.
 s,pp=co
 class T:
  __slots__=('a','b')
  def __init__(self,a,b=None):
   if isinstance(a,T):self.a,self.b=a.a,a.b
   else:self.a,self.b=F(a),F(0)if b is None else F(b)
  def __add__(self,e):y=T(e);return T(self.a+y.a,self.b+y.b)
  __radd__=__add__
  def __neg__(self):return T(-self.a,-self.b)
  def __sub__(self,e):return self+-T(e)
  def __rsub__(self,e):return T(e)+(-self)
  def __mul__(self,e):
   y=T(e);a,b=self.a,self.b;c,d=y.a,y.b;return T(a*c-pp*b*d,a*d+b*c+s*b*d)
  __rmul__=__mul__
  def __bool__(self):return bool(self.a)or bool(self.b)
  def norm(self):return self.a**2+s*self.a*self.b+pp*self.b**2
  def inv(self):
   n=self.norm();assert n,'nonunit finite extension norm';return T((self.a+s*self.b)/n,-self.b/n)
  def __truediv__(self,e):return self*T(e).inv()
  def __rtruediv__(self,e):return T(e)*self.inv()
  def __pow__(self,n):
   if n==0:return T(1)
   if n%2:return self**(n-1)*self
   h=self**(n//2);return h*h
  def __repr__(self):return str((self.a,self.b))
 return T
