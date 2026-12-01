"""Small explicit rational double quotient (monic clock degree ≤2) and polynomial ring.
No external algebraic-field heuristic. All inverse calls use exact rational Euclid."""
from flint import fmpq_poly as Q,fmpq
from importlib.machinery import SourceFileLoader
from pathlib import Path
base=SourceFileLoader('bilateralClockShape',str(Path(__file__).resolve().parent.parent/'sdirk-eight-depth-seven-bilateral-thirteen-diagonals/shape.py')).load_module()
def field(d):
 G,A,B,C=base.run(d);mod=Q(base.pol['d'+str(d)]);m=len(G)-1;assert m in (1,2) and G[-1]==1
 red=lambda q:Q(q)%mod
 def vi(q):
  div,a,_=q.xgcd(mod);assert div==1;return red(a)
 class E:
  __slots__=('a','b')
  def __init__(self,a=0,b=0):
   if isinstance(a,E):self.a,self.b=a.a,a.b;return
   self.a=red(a);self.b=red(b)
   if m==1 and not self.b.is_zero():self.a=red(self.a-self.b*G[0]);self.b=Q()
  def __bool__(self):return not(self.a.is_zero() and self.b.is_zero())
  def __eq__(self,v):
   c=E(v);return self.a==c.a and self.b==c.b
  def __neg__(self):return E(-self.a,-self.b)
  def __add__(self,v):
   if isinstance(v,P):return NotImplemented
   c=E(v);return E(self.a+c.a,self.b+c.b)
  __radd__=__add__
  def __sub__(self,v):
   if isinstance(v,P):return NotImplemented
   return self+(-E(v))
  def __rsub__(self,v):return E(v)+(-self)
  def __mul__(self,v):
   if isinstance(v,P):return NotImplemented
   c=E(v)
   if self.b.is_zero() or c.b.is_zero():return E(self.a*c.a,self.b*c.a+self.a*c.b)
   e=self.b*c.b;return E(self.a*c.a-e*G[0],self.a*c.b+self.b*c.a-e*G[1])
  __rmul__=__mul__
  def inverse(self):
   if self.b.is_zero():return E(vi(self.a))
   u=self.a-self.b*G[1];den=red(self.a*u+G[0]*self.b*self.b);v=vi(den);return E(u*v,-self.b*v)
  def __truediv__(self,v):return self*E(v).inverse()
  def __pow__(self,k):
   z=E(1);v=self
   while k:
    if k%2:z=z*v
    k//=2
    if k:v=v*v
   return z
 class P:
  __slots__=('c',)
  def __init__(self,c=0):
   if isinstance(c,P):self.c=c.c;return
   self.c=[E(v) for v in c] if isinstance(c,(tuple,list)) else [E(c)]
   while self.c and not self.c[-1]:self.c.pop()
  def degree(self):return len(self.c)-1
  def __bool__(self):return bool(self.c)
  def __eq__(self,v):return self.c==P(v).c
  def __neg__(self):return P([-v for v in self.c])
  def __add__(self,v):
   v=P(v);s=self.c;t=v.c;return P([(s[i] if i<len(s) else E())+(t[i] if i<len(t) else E()) for i in range(max(len(s),len(t)))])
  __radd__=__add__
  def __sub__(self,v):return self+(-P(v))
  def __rsub__(self,v):return P(v)+(-self)
  def __mul__(self,v):
   if not isinstance(v,P):return P([v*x for x in self.c])
   r=[E()]*(len(v.c)+len(self.c))
   for i,a in enumerate(self.c):
    for j,b in enumerate(v.c):r[i+j]=r[i+j]+a*b
   return P(r)
  __rmul__=__mul__
  def __pow__(self,k):
   r=P(1);s=self
   while k:
    if k%2:r=r*s
    k//=2
    if k:s=s*s
   return r
  def __call__(self,x):
   t=E(0) if not isinstance(x,P) else P(0)
   for a in reversed(self.c):t=t*x+a
   return t
  def integral(self):return P([E()]+[a*E(fmpq(1,i+1)) for i,a in enumerate(self.c)])
  def quo(self,v):
   v=P(v);r=P(self);q=P();a=v.c[-1].inverse()
   while r and r.degree()>=v.degree():
    t=P([0]*(r.degree()-v.degree())+[r.c[-1]*a]);q=q+t;r=r-v*t
   return q,r
  def exact(self,v):
   q,r=self.quo(v);assert not r;return q
  def gcd(self,v):
   a=self;b=P(v)
   while b:a,b=b,a.quo(b)[1]
   return a*a.c[-1].inverse() if a else a
 g=E(Q([0,1]));x=E(0,1);y=-(E(A)*x+E(C))/(x+E(B));return E,P,g,x,y,G,mod
