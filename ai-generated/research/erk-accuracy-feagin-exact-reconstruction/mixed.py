"""Integers in a tensor of quadratic tower and one cubic root.
The cubic generator is scaled to a monic integral equation, enabling the
same integer common-denominator tree recurrence as the quadratic case.
"""
from functools import cache
from collections import Counter
from feagin import Algebra,Q,G,ctx,arb,fmpq,load,store
import math
class Mixed(Algebra):
 def __init__(self,base,polynomial,isolate):
  self.base=base;self.poly=tuple(map(int,polynomial));self.isolate=tuple(map(Q,isolate))
  # Polynomial descending (a,b,c,d), u=a alpha. u^3=-b u²-a c u-a² d.
  a,b,c,d=self.poly;self.a=a;self.r0=(-a*a*d,-a*c,-b)
  self.d=3*base.d;self.names=(*base.names,'u');self.squares=base.squares
  self.zero=(G.mpz(0),)*self.d;self.one=self.const(1)
  self.generators={k:v+(G.mpz(0),)*(2*base.d)for k,v in base.generators.items()}
  self.generators['u']=tuple(G.mpz(i==base.d)for i in range(self.d))
  @cache
  def cp(k):
   if k<3:return tuple(1 if i==k else 0 for i in range(3))
   z=[0]*3
   for i,v in enumerate(self.r0):
    for j,x in enumerate(cp(k-3+i)):z[j]+=v*x
   return tuple(z)
  self.mult=[]
  for i in range(self.d):
   zi,zi0=divmod(i,base.d);R=[]
   for j in range(self.d):
    zj,zj0=divmod(j,base.d);out=[]
    for k,u in base.mult[zi0][zj0]:
     for l,v in enumerate(cp(zi+zj)):
      if v:out.append((l*base.d+k,G.mpz(u*v)))
    R.append(tuple(out))
   self.mult.append(tuple(R))
  self.mult=tuple(self.mult)
  # Cubic sign-change plus monotone derivative on rational isolating interval.
  lo,hi=self.isolate;assert lo>0 and lo<hi and self.peval(lo)*self.peval(hi)<0
  # Derivative 3a x²+2b x+c; here a>0,b<0. Lower bound directly.
  assert a>0 and b<0 and 3*a*lo*lo+2*b*hi+c>0
 def peval(self,x):
  a,b,c,d=self.poly;return ((a*x+b)*x+c)*x+d
 def arb_basis(self):return self._arb_basis_at(ctx.prec)
 @cache
 def _arb_basis_at(self,precision):
  assert ctx.prec==precision
  lo,hi=self.isolate;sgn=self.peval(lo)>0
  for _ in range(ctx.prec+16):
   d=(lo+hi)/2;v=self.peval(d)
   if not v:lo=hi=d;break
   if (v>0)==sgn:lo=d
   else:hi=d
  # Use exact rational endpoint balls and their union.
  u=arb(fmpq(str(lo))).union(arb(fmpq(str(hi))))*int(self.a)
  q=self.base.arb_basis()
  return q+[u*x for x in q]+[(u*u)*x for x in q]
def mixed_store(ring,T):
 if not isinstance(ring,Mixed):return store(ring,T)
 z=store(ring,T)
 z.update(kind='quadratic-cubic',cubicPolynomial=list(ring.poly),cubicRootIsolation=list(map(str,ring.isolate)),baseNames=list(ring.base.names))
 return z
def mixed_load(z):
 if z.get('kind')!='quadratic-cubic':return load(z)
 b=Algebra(z['baseNames'],z['squares']);r=Mixed(b,z['cubicPolynomial'],z['cubicRootIsolation'])
 A=tuple(tuple(tuple(map(Q,a))for a in row)for row in z['A'])
 w=tuple(tuple(map(Q,a))for a in z['b']);assert len(A)==len(w) and all(len(row)==i for i,row in enumerate(A))
 assert all(len(a)==r.d for row in A+(w,)for a in row)
 return r,(A,w)
