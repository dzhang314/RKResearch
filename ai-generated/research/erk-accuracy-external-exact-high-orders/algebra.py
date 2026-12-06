"""Exact arithmetic in an iterated quadratic algebra, with real interval evaluation.
A basis is indexed by subsets of the radical generators.  Each generator squared
is an integer linear combination of basis elements in earlier generators.
All exact order calculations use one integer denominator, never floating point.
"""
from functools import cache
from collections import Counter
from core import Q,Z,G,trees,size,fac,sym
from flint import arb,ctx,fmpq
import re,ast,operator,math

class Algebra:
 def __init__(self,names,squares):
  self.names=tuple(names); self.squares=tuple(tuple(map(Z,row)) for row in squares)
  self.d=1<<len(names)
  assert len(squares)==len(names)
  assert all(len(row)==1<<i for i,row in enumerate(squares))
  self.zero=(Z(0),)*self.d
  self.one=self.const(1)
  @cache
  def reduction(e):
   i=next((i for i,k in reversed(list(enumerate(e))) if k>=2),None)
   if i is None:
    return ((sum(k<<j for j,k in enumerate(e)),Z(1)),)
   q=list(e);q[i]-=2;out=Counter()
   for j,c in enumerate(self.squares[i]):
    if c:
     for k,v in reduction(tuple(x+((j>>l)&1) for l,x in enumerate(q))):
      out[k]+=c*v
   return tuple((k,v) for k,v in out.items() if v)
  self.mult=tuple(tuple(reduction(tuple(((i>>k)&1)+((j>>k)&1) for k in range(len(names))))
            for j in range(self.d)) for i in range(self.d))
  self.generators={name:tuple(Z(j==1<<i) for j in range(self.d)) for i,name in enumerate(names)}
 def const(self,x):return (x,)+(Z(0),)*(self.d-1)
 def add(self,a,b):return tuple(x+y for x,y in zip(a,b))
 def neg(self,a):return tuple(-x for x in a)
 def sub(self,a,b):return tuple(x-y for x,y in zip(a,b))
 def scale(self,a,c):return tuple(x*c for x in a)
 def mul(self,a,b):
  if not any(a[1:]):return self.scale(b,a[0])
  if not any(b[1:]):return self.scale(a,b[0])
  ans=[Z(0)]*self.d
  bb=[(j,y)for j,y in enumerate(b)if y]
  for i,x in enumerate(a):
   if x:
    for j,y in bb:
     xy=x*y
     for k,v in self.mult[i][j]:ans[k]+=xy*v
  return tuple(ans)
 def sum(self,v):
  ans=[Z(0)]*self.d
  for a in v:
   for i,x in enumerate(a):ans[i]+=x
  return tuple(ans)
 def dot(self,a,b):return self.sum(self.mul(x,y)for x,y in zip(a,b)if any(x)and any(y))
 def prod(self,v):
  ans=self.one
  for a in v:
   ans=self.mul(ans,a)
   if not any(ans):return self.zero
  return ans
 def expr(self,source):
  """Literal rational expression with named radicals, no eval and no irrational division."""
  def go(x):
   if isinstance(x,ast.Constant) and type(x.value)is int:return self.const(Q(x.value))
   if isinstance(x,ast.Name):return tuple(map(Q,self.generators[x.id]))
   if isinstance(x,ast.UnaryOp) and isinstance(x.op,ast.USub):return self.neg(go(x.operand))
   if isinstance(x,ast.BinOp):
    a,b=go(x.left),go(x.right)
    if isinstance(x.op,ast.Add):return self.add(a,b)
    if isinstance(x.op,ast.Sub):return self.sub(a,b)
    if isinstance(x.op,ast.Mult):return self.mul(a,b)
    if isinstance(x.op,ast.Div):
     assert not any(b[1:]) and b[0]
     return self.scale(a,Q(1,b[0]))
   raise ValueError(ast.dump(x))
  return go(ast.parse(str(source),mode='eval').body)
 def arb_basis(self):
  u=[arb(1)]
  for c in self.squares:
   a=sum((arb(int(x))*z for x,z in zip(c,u)),arb(0))
   assert a>0
   u.extend([a.sqrt()*z for z in u]) # evaluate positive root; old list in RHS
  return u
 def evaluate(self,a,basis):
  def cv(x):
   x=Q(x);return arb(fmpq(int(x.numerator),int(x.denominator)))
  return sum((cv(x)*z for x,z in zip(a,basis) if x),arb(0))
 def dyadic_round(self,a,q):
  """Certified RNE. Exact dyadic ties in rational field handled exactly."""
  if not any(a[1:]):
   with G.context(precision=q):return Q(G.mpfr(Q(a[0])))
  prev=ctx.prec;prec=max(128,q+40)
  try:
   while prec<=8192:
    ctx.prec=prec;v=self.evaluate(a,self.arb_basis())
    def endpoint(z):
     m,e=z.man_exp();return Q(str(m))*Q(2)**int(e)
    lo,hi=endpoint(v.lower()),endpoint(v.upper())
    with G.context(precision=q):
     x,y=Q(G.mpfr(lo)),Q(G.mpfr(hi))
    if x==y:return x
    prec*=2
   raise ArithmeticError('Unresolved binary midpoint')
  finally:ctx.prec=prev

def exact_weights(ring,T,N):
 A,b=T;s=len(b);D=Z(1)
 for row in A+(b,):
  for a in row:
   for x in a:D=G.lcm(D,Q(x).denominator)
 def cv(a):return tuple(Z(x*D)for x in a)
 R=tuple(tuple((j,cv(a))for j,a in enumerate(row)if any(a))for row in A)
 B=tuple((j,cv(a))for j,a in enumerate(b)if any(a))
 one=(ring.one,)*s
 def phi(t):
  if not t:return one
  ch=[av(x)for x in t]
  return tuple(ring.prod(v)for v in zip(*ch))
 @cache
 def av(t):
  v=phi(t)
  return tuple(ring.sum(ring.mul(a,v[j])for j,a in r if any(v[j]))for r in R)
 ans=[]
 for n in range(1,N+1):
  ans.append([ring.sum(ring.mul(a,v[j])for j,a in B if any(v[j]))
              for v in (phi(t)for t in trees(n))])
 av.cache_clear()
 return D,ans

def clocks(ring,T):return tuple(ring.sum(row)for row in T[0])
def roundT(ring,T,q):
 return tuple(tuple(ring.dyadic_round(a,q)for a in row)for row in T[0]),tuple(ring.dyadic_round(a,q)for a in T[1])
def store(ring,T):
 return {'names':ring.names,'squares':[[str(x)for x in row]for row in ring.squares],
         'A':[[list(map(str,a))for a in row]for row in T[0]],'b':[list(map(str,a))for a in T[1]]}
def load(z):
 ring=Algebra(z['names'],z['squares'])
 A=tuple(tuple(tuple(map(Q,a))for a in row)for row in z['A'])
 b=tuple(tuple(map(Q,a))for a in z['b'])
 assert len(A)==len(b)
 assert all(len(row)==i for i,row in enumerate(A))
 assert all(len(a)==ring.d for row in A+(b,)for a in row)
 return ring,(A,b)
