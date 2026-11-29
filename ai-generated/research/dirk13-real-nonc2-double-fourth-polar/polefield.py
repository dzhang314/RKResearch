from flint import fmpq_poly as poly,fmpq
from math import prod
Amin=poly([5,30,15]);Bmin=poly([-5,-30,15,20]);Cmin=poly([1,6,-9,-4,6])
class R:
 __slots__=('p','q','b')
 def __init__(self,p=0,q=0,b=1):
  pp,qq,bb=map(poly,(p,q,b));assert bb
  if not(pp or qq):self.p=poly();self.q=poly();self.b=poly([1]);return
  gd=pp.gcd(qq).gcd(bb)
  if gd.degree()>0:pp,qq,bb=pp//gd,qq//gd,bb//gd
  lc=bb[bb.degree()];self.p=pp/lc;self.q=qq/lc;self.b=bb/lc
 def __neg__(s):return R(-s.p,-s.q,s.b)
 def __bool__(s):return bool(s.p or s.q)
 def __eq__(s,v):
  if not isinstance(v,(R,int,fmpq)):return False
  v=cv(v);return s.p==v.p and s.q==v.q and s.b==v.b
 def __add__(s,v):
  if not isinstance(v,(R,int,fmpq)):return NotImplemented
  v=cv(v)
  return R(s.p*v.b+v.p*s.b,s.q*v.b+v.q*s.b,s.b*v.b)
 __radd__=__add__
 def __sub__(s,v):
  if not isinstance(v,(R,int,fmpq)):return NotImplemented
  return s+(-cv(v))
 def __rsub__(s,v):return -s+v
 def __mul__(s,v):
  if not isinstance(v,(R,int,fmpq)):return NotImplemented
  v=cv(v)
  return R(Amin*s.p*v.p-Cmin*s.q*v.q,Amin*(s.p*v.q+s.q*v.p)-Bmin*s.q*v.q,Amin*s.b*v.b)
 __rmul__=__mul__
 def inv(s):
  assert s
  return R((Amin*s.p-Bmin*s.q)*s.b,-Amin*s.q*s.b,Amin*s.p**2-Bmin*s.p*s.q+Cmin*s.q**2)
 def __truediv__(s,v):return s*cv(v).inv()
 def __rtruediv__(s,v):return cv(v)*s.inv()
 def __pow__(s,n):
  v=R(1)
  for i in range(n):v=v*s
  return v
 def __repr__(s):return '(('+str(s.p)+')+t*('+str(s.q)+'))/('+str(s.b)+')'
def cv(x):return x if isinstance(x,R)else R(x)
def factor(x):return str(x)
z=cv(0);o=cv(1);t0=R(0,1);a=R([0,1]);d=z
def kk(n):return cv(fmpq(str(n)))
class P:
 def __init__(self,d):
  self.c=list(d)
  while self.c and not self.c[-1]:self.c.pop()
 def __getitem__(self,n):return self.c[n]if 0<=n<len(self.c)else z
 def __add__(a,b):
  b=p(b);return P([a[i]+b[i]for i in range(max(len(a.c),len(b.c)))])
 __radd__=__add__
 def __neg__(a):return P([-t for t in a.c])
 def __sub__(a,b):return a+-p(b)
 def __rsub__(a,b):return p(b)+(-a)
 def __mul__(a,b):
  b=p(b);ns=len(a.c)+len(b.c)-1
  return P([sum((a[j]*b[i-j]for j in range(max(0,i-len(b.c)+1),min(i+1,len(a.c)))),z)for i in range(ns)])
 __rmul__=__mul__
 def __truediv__(a,b):return P([q/b for q in a.c])
 def __pow__(a,n):
  out=p(o)
  for _ in range(n):out=out*a
  return out
 def __call__(a,x):
  v=z
  for q in reversed(a.c):v=q+x*v
  return v
 def __divmod__(a,b):
  c=a.c[:];n=max(0,len(c)-len(b.c)+1);out=[z]*n
  for k in range(n-1,-1,-1):
   q=c[k+len(b.c)-1]/b.c[-1];out[k]=q
   for j,w in enumerate(b.c):c[k+j]-=w*q
  return P(out),P(c)
 def integ(a):return P([z]+[v/(j+1)for j,v in enumerate(a.c)])
def p(a):return a if isinstance(a,P)else P([a])
Y=P([z,o]);O=p(z);I=p(o)
def hull(y):
 c=I
 for v in y:c*=Y-v
 return c
def card(y,i):
 h=hull(y[:i]+y[i+1:]);return h/h(y[i])
def inter(y,v):return sum((card(y,i)*a for i,a in enumerate(v)),O)
def certdiv(f,h):
 a,b=divmod(f,h);assert not b.c;return a
def dp(y,g):
 PP=[[],[],[]];QQ=[[],[],[]]
 def target():
  return [O,O,I]+[inter(y[1:k+3],v)for k,v in enumerate(PP)if len(v)==k+2]
 def T(px):
  P0=target();return sum((pt*w for pt,w in zip(P0,px.c)),O)
 for j in range(1,len(y)):
  v=y[:j+1];x=y[j];gg=g[j];aa=[]
  for i in range(j+1):
   c=card(v,i);aa.append(c.integ()(x)+gg*T(c)(x))
  for k in range(3):
   if len(PP[k])<k+2:PP[k].append((sum((a*t**(k+3)for a,t in zip(aa,v)),z)-x**(k+4)/(k+4))/gg)
   if len(QQ[k])<k+2:QQ[k].append(sum((a*h*(t**k if k else o)for a,h,t in zip(aa,g,v)),z)/gg)
 S=hull(y);q=inter(y,g);K0=T(S);A=certdiv(S.integ()+q*K0,S);LL=[];D=[];kk=[]
 for m,h in enumerate(QQ):
  if len(h)<m+2:break
  k,f=divmod(q*Y**m,S);L=inter(y[1:m+3],h)-T(f);E=certdiv(f.integ()-q*L,S);LL.append(L);D.append(E);kk.append(k)
 U=[];C=[]
 for m in range(1,len(LL)):
  U.append(K0*kk[m]-LL[m]+Y**m*LL[0]);C.append(Y**m*D[0]-A*kk[m]-D[m])
 return S,q,K0,A-LL[0],D[0],U,C
