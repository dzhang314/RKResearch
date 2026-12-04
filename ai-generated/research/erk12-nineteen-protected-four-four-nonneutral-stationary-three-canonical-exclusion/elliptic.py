"""Finite certificates on the original harmonic quadratic cover.  Q[alpha][t,y], y^2=d(t)."""
import re,sys,ast
from collections import Counter
from functools import lru_cache
from flint import nmod_poly as NP, fmpq_poly, fmpz
from flint.types import _gr as gr
from lobatto import K,mod,roots
NATIVE=True  # this certificate always constructs its exact characteristic-zero data
pr=5051;wr=4190
U=gr.gr_nf_ctx.new(mod);Poly=gr.gr_gr_poly_ctx.new(U)
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
def qp(q):
 return int(q.numerator)*pow(int(q.denominator),-1,pr)%pr
def fp(v):
 r=0
 for e in reversed(v.w.coeffs()):r=(r*wr+qp(e))%pr
 return r
assert fmpz(pr).is_prime() and not fp(K(mod))
def np(v):return v if isinstance(v,NP) else NP([int(v)%pr],pr)
@lru_cache(maxsize=300)
def scalar(v):
 a=U(0);w=U.gen()
 for q in reversed(v.w.coeffs()):a=a*w+U(q)
 return Poly(a)
def raw(v,q,b):
 z=object.__new__(P);z.v=v;z.q=q;z.b=b;return z
def convert(v):
 txt=repr(v)
 deg=max((int(e) if e else 1 for e in re.findall(r'\bx(?:\^(\d+))?',txt)),default=0 if v else -1)
 txt=re.sub(r'(\d+)/(\d+)',lambda m:str((int(m[1])%pr)*pow(int(m[2]),-1,pr)%pr),txt)
 def expr(x):
  if isinstance(x,ast.Expression):return expr(x.body)
  if isinstance(x,ast.Constant): assert isinstance(x.value,int);return x.value
  if isinstance(x,ast.Name):return {'a':wr,'x':NP([0,1],pr)}[x.id]
  if isinstance(x,ast.UnaryOp) and isinstance(x.op,ast.USub):return -expr(x.operand)
  assert isinstance(x,ast.BinOp);a,b=expr(x.left),expr(x.right)
  if isinstance(x.op,ast.Pow):
   assert isinstance(b,int) and b>=0
   return pow(a,b,pr) if isinstance(a,int) else a**b
  if isinstance(x.op,ast.Mult):return a*b
  if isinstance(x.op,ast.Add):return a+b
  assert isinstance(x.op,ast.Sub);return a-b
 return raw(v,np(expr(ast.parse(txt.replace('^','**'),mode='eval'))),deg)
class P:
 __slots__=('v','q','b')
 def __init__(s,v=0):
  if isinstance(v,P):s.v,s.q,s.b=v.v,v.q,v.b;return
  if isinstance(v,K):s.q=np(fp(v));s.v=scalar(v) if NATIVE else None
  else:s.q=np(v);s.v=Poly(int(v)) if NATIVE else None
  s.b=0 if s.v or s.q else -1
 def __bool__(a):return bool(a.v) if NATIVE else bool(a.q)
 def __neg__(a):return raw(-a.v if NATIVE else None,-a.q,a.b)
 def __add__(a,b):
  b=P(b);return raw(a.v+b.v if NATIVE else None,a.q+b.q,max(a.b,b.b))
 __radd__=__add__
 def __sub__(a,b):return a+-P(b)
 def __rsub__(a,b):return P(b)+-a
 def __mul__(a,b):
  b=P(b)
  if not a or not b:return P(0)
  return raw(a.v*b.v if NATIVE else None,a.q*b.q,a.b+b.b)
 __rmul__=__mul__
 def __pow__(a,n):return raw(a.v**n if NATIVE else None,a.q**n,0 if not n else n*a.b)
 def deg(a):
  if not a:return -1
  if not NATIVE:return a.q.degree()
  if a.q.degree()==a.b:return a.b
  txt=repr(a.v)
  a.b=max((int(e) if e else 1 for e in re.findall(r'\bx(?:\^(\d+))?',txt)),default=0)
  return a.b
 def div(a,b):
  assert b
  if not a:return ZERO
  u,r=divmod(a.q,b.q);assert not r and b.q.degree()==b.deg()
  if NATIVE:
   v,e=Poly.euclidean_divrem(a.v,b.v);assert not e
  else:v=None
  return raw(v,u,a.b-b.deg())
 def gcd(a,b):
  if not a:return convert(b.v.gcd(Poly(0))) if NATIVE else raw(None,b.q.gcd(np(0)),b.deg())
  if not b:return b.gcd(a)
  g=a.q.gcd(b.q)
  if not NATIVE:return raw(None,g,g.degree())
  if g.degree()==0 and (a.deg()==a.q.degree() or b.deg()==b.q.degree()):return ONE
  if b.deg()<=a.deg() and b.deg()==g.degree() and not Poly.euclidean_rem(a.v,b.v):
   return convert(b.v.gcd(Poly(0)))
  return convert(a.v.gcd(b.v))
 def __eq__(a,b):
  b=P(b);return a.v==b.v if NATIVE else a.q==b.q
ZERO=P();ONE=P(1)
T=raw(Poly.gen() if NATIVE else None,NP([0,1],pr),1)
rad=ONE
class B:
 __slots__=('a','b')
 def __init__(s,a=0,b=0):
  if isinstance(a,B):s.a,s.b=a.a,a.b;return
  s.a=P(a);s.b=P(b)
 def __bool__(s):return bool(s.a or s.b)
 def __neg__(s):return B(-s.a,-s.b)
 def __add__(s,o):
  o=B(o);return B(s.a+o.a,s.b+o.b)
 __radd__=__add__
 def __sub__(s,o):return s+-B(o)
 def __mul__(s,o):
  o=B(o)
  return B(s.a*o.a+s.b*o.b*rad,s.a*o.b+s.b*o.a)
 __rmul__=__mul__
 def __pow__(s,n):
  if n==0:return B(1)
  if n==1:return s
  x=(s*s)**(n//2);return x*s if n%2 else x
 def norm(s):return s.a*s.a-s.b*s.b*rad
 def same(s,o):return s.a==o.a and s.b==o.b
 def cnst(s):return not s.b and s.a.deg()<=0
 def divc(s,q):return B(s.a.div(q),s.b.div(q))
 def divif(s,g):
  if not g.b:
   if not g.a.q:return None
   if s.a.q%g.a.q or s.b.q%g.a.q:return None
   if NATIVE and (Poly.euclidean_rem(s.a.v,g.a.v) or Poly.euclidean_rem(s.b.v,g.a.v)):return None
   return B(s.a.div(g.a),s.b.div(g.a))
  nn=g.a.q*g.a.q-g.b.q*g.b.q*rad.q
  if not nn:return None
  ca=s.a.q*g.a.q-s.b.q*g.b.q*rad.q;cb=s.b.q*g.a.q-s.a.q*g.b.q
  if ca%nn or cb%nn:return None
  n=g.norm();aa=s.a*g.a-s.b*g.b*rad;bb=s.b*g.a-s.a*g.b
  if NATIVE and (Poly.euclidean_rem(aa.v,n.v) or Poly.euclidean_rem(bb.v,n.v)):return None
  return B(aa.div(n),bb.div(n))
guards=[]; registry={}
@lru_cache(maxsize=10000)
def pw(i,n):return guards[i]**n
def init(d):
 global rad
 rad=d;guards.clear();registry.clear();pw.cache_clear()
def intern(u):
 key=(str(u.a.q),str(u.b.q));ls=registry.setdefault(key,[])
 for i in ls:
  if guards[i].same(u):return i
 i=len(guards);guards.append(u);ls.append(i);return i
def cf(n,d=None):
 h=object.__new__(R);h.n=n;d=Counter() if d is None or not n else d.copy()
 for i in list(d):
  while d[i]:
   q=n.divif(guards[i])
   if q is None:break
   n=q;d[i]-=1
  if not d[i]:del d[i]
 h.n=n;h.d=d;return h
class R:
 __slots__=('n','d')
 def __init__(s,x=0):
  if isinstance(x,R):s.n,s.d=x.n,x.d;return
  s.n=B(x);s.d=Counter()
 def __bool__(s):return bool(s.n)
 def __neg__(s):return cf(-s.n,s.d)
 def __add__(s,o):
  o=R(o)
  if not s:return o
  if not o:return s
  d=s.d|o.d
  def addn(q):
   r=q.n
   for i,j in (d-q.d).items():r=r*pw(i,j)
   return r
  return cf(addn(s)+addn(o),d)
 __radd__=__add__
 def __sub__(s,o):return s+-R(o)
 def __rsub__(s,o):return R(o)+-s
 def __mul__(s,o):
  o=R(o);return cf(s.n*o.n,s.d+o.d)
 __rmul__=__mul__
 def __truediv__(s,o):
  o=R(o);assert o
  d=s.d.copy();v=s.n
  for i,n in o.d.items():
   if i in d:
    k=min(n,d[i]);n-=k;d[i]-=k
    if not d[i]:del d[i]
   if n:v=v*pw(i,n)
  u=o.n
  # Numeric field constants need no symbolic guard.
  if u.cnst():return cf(v.divc(u.a),d)
  # Equivalent denominators from independently assembled expressions are harmless.
  j=intern(u);d[j]+=1
  return cf(v,d)
 def __rtruediv__(s,o):return R(o)/s
 def __pow__(s,n):return cf(s.n**n,Counter({i:n*j for i,j in s.d.items()}))
