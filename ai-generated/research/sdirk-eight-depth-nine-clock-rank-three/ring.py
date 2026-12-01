"""Products of two ordered roots over each complete finite residual field."""
from flint import nmod_poly as F,fq_default_ctx as FF,fq_default_poly_ctx as FK,fmpz_mod_poly_ctx as PC
def staged(arr,k):
 gg={}
 for inds,w in arr.to_dict().items():
  i=int(inds[0]);key=tuple(map(int,inds[1:]))if k else int(inds[1]);gg.setdefault(key,{})[i]=int(w)
 return {q:[h.get(i,0)for i in range(max(h)+1)]for q,h in gg.items()}
def openfield(ph,p):
 return FF(modulus=PC(p)(list(map(int,ph))),var='g')if ph.degree()>1 else FF(p,1)
def image(K,phi,p,c):return K(list(map(int,F(list(map(int,c)),p)%phi)))
def coord(K,phi,p):return K.gen()if phi.degree()>1 else K(-int(phi[0])*pow(int(phi[1]),-1,p)%p)
class PairRing:
 def __init__(self,K,s,p):self.K=K;self.s=s;self.p=p;self.z=K(0)
 def __call__(self,a,b=None):
  if isinstance(a,Pair):return a
  cv=lambda q:q if hasattr(q,"to_list")else self.K(q)
  return Pair(self,cv(a),self.z if b is None else cv(b))
class Pair:
 def __init__(self,R,a,b):self.R=R;self.a=a;self.b=b
 def __add__(self,y):
  y=self.R(y);return self.R(self.a+y.a,self.b+y.b)
 __radd__=__add__
 def __neg__(self):return self.R(-self.a,-self.b)
 def __sub__(self,y):return self+(-self.R(y))
 def __rsub__(self,y):return self.R(y)-self
 def __mul__(self,y):
  y=self.R(y);t=self.b*y.b;return self.R(self.a*y.a-self.R.p*t,self.a*y.b+self.b*y.a+self.R.s*t)
 __rmul__=__mul__
 def __pow__(self,k):
  if k<0:return self.inv()**(-k)
  r=self.R(1);t=self
  while k:
   if k%2:r=r*t
   t=t*t;k//=2
  return r
 def cnj(self):return self.R(self.a+self.R.s*self.b,-self.b)
 def nr(self):return self.a*(self.a+self.R.s*self.b)+self.R.p*self.b*self.b
 def unit(self):return not self.nr().is_zero()
 def inv(self):
  d=self.nr()
  if d.is_zero():raise ZeroDivisionError('fit pole')
  t=self.cnj();return self.R(t.a/d,t.b/d)
 def __truediv__(self,y):return self*self.R(y).inv()
 def __rtruediv__(self,y):return self.inv()*self.R(y)
 def is_zero(self):return self.a.is_zero()and self.b.is_zero()
