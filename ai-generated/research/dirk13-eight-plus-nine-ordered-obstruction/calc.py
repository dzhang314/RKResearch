from flint import fmpq_mpoly_ctx,fmpq_mpoly,fmpq
from math import prod
ctx=fmpq_mpoly_ctx.get(('t','a','d'));Omp=ctx.constant(0);Imp=ctx.constant(1)
def mp(x):return x if isinstance(x,fmpq_mpoly)else ctx.constant(fmpq(x))
class R:
 __slots__=('n','b')
 def __init__(s,n,b=Imp,ready=False):
  n,b=mp(n),mp(b);assert b
  if not n:s.n=Omp;s.b=Imp;return
  if not ready:
   g=n.gcd(b)
   if not g.is_one():n=n//g;b=b//g
  lc=b.leading_coefficient()
  if lc!=1:n=n/lc;b=b/lc
  s.n=n;s.b=b
 def __neg__(s):return R(-s.n,s.b,True)
 def __bool__(s):return bool(s.n)
 def __eq__(s,v):
  if not isinstance(v,(R,int,fmpq)):return False
  v=cv(v);return s.n==v.n and s.b==v.b
 def __add__(s,v):
  if not isinstance(v,(R,int,fmpq)):return NotImplemented
  v=cv(v)
  if not s:return v
  if not v:return s
  if s.b==v.b:return R(s.n+v.n,s.b)
  g=s.b.gcd(v.b);a=s.b//g;b=v.b//g;n=s.n*b+v.n*a
  if not n:return cv(0)
  if not g.is_one():
   g2=n.gcd(g);n=n//g2;g=g//g2
  return R(n,a*b*g,True)
 __radd__=__add__
 def __sub__(s,v):
  if not isinstance(v,(R,int,fmpq)):return NotImplemented
  return s+-cv(v)
 def __rsub__(s,v):return -s+v
 def __mul__(s,v):
  if not isinstance(v,(R,int,fmpq)):return NotImplemented
  v=cv(v)
  if not s or not v:return cv(0)
  g1=s.n.gcd(v.b);g2=v.n.gcd(s.b)
  return R((s.n//g1)*(v.n//g2),(s.b//g2)*(v.b//g1),True)
 __rmul__=__mul__
 def __truediv__(s,v):
  if not isinstance(v,(R,int,fmpq)):return NotImplemented
  v=cv(v);assert v;return s*R(v.b,v.n,True)
 def __rtruediv__(s,v):return cv(v)/s
 def __pow__(s,k):
  if k<0:return R(s.b**(-k),s.n**(-k),True)
  return R(s.n**k,s.b**k,True)
def cv(x):return x if isinstance(x,R)else R(x)
def factors(x):return x.factor()
def factor(v):return str(factors(v.n))+' / '+str(factors(v.b))
def kk(n):return cv(fmpq(str(n)))
t0,a,d=[R(ctx.gen(i))for i in range(3)];o=cv(1);z=cv(0)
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
