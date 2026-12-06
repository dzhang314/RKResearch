#!/usr/bin/env python3
"""Positive analytic expression series and finite real Taylor tube bounds."""
from flint import arb,arb_poly,arb_series,ctx
from gmpy2 import mpq as Q
import math
import signed_tail as S

cv=S.cv;hi=S.hi;lo=S.lo;up=S.up
def aabs(x):return max(Q(0),hi(abs(x)))
def pos(x):return x[0]>0 if isinstance(x,arb_series) else x>0
def finite(x):
 if isinstance(x,arb_series):return all(z.is_finite()for z in x.coeffs())
 return x.is_finite()
def scalar(x):return x if isinstance(x,arb)else cv(x)
def abslow(x):
 a,b=lo(x),hi(x)
 return Q(0)if a<=0<=b else min(abs(a),abs(b))
def expm1(x):return x.exp()-1 if isinstance(x,arb_series)else x.expm1()
def log1p(x):return (1+x).log()if isinstance(x,arb_series)else x.log1p()

class Unresolved(ArithmeticError):pass
class Major:
 """A signed constant enclosure and fixed positive centered majorant."""
 def __init__(self,c,u):self.c=scalar(c);self.u=u
 def asmajor(self,v):return v if isinstance(v,Major)else Major(v,self.u*0)
 def __add__(self,v):
  v=self.asmajor(v);return Major(self.c+v.c,self.u+v.u)
 __radd__=__add__
 def __neg__(self):return Major(-self.c,self.u)
 def __sub__(self,v):return self+-self.asmajor(v)
 def __rsub__(self,v):return self.asmajor(v)+-self
 def __mul__(self,v):
  v=self.asmajor(v);return Major(self.c*v.c,self.u*cv(aabs(v.c))+v.u*cv(aabs(self.c))+self.u*v.u)
 __rmul__=__mul__
 def inv(self):
  C=cv(abslow(self.c));u=self.u
  if not C>0 or not pos(C-u):raise Unresolved('analytic_majorant_domain')
  return Major(1/self.c,u/(C*(C-u)))
 def __truediv__(self,v):return self*self.asmajor(v).inv()
 def __rtruediv__(self,v):return self.asmajor(v)*self.inv()
 def __pow__(self,n):
  if n<0:return self.inv()**(-n)
  x=self.asmajor(1)
  for i in range(n):x=x*self
  return x
 def exp(self):
  c=self.c.exp();return Major(c,expm1(self.u)*cv(aabs(c)))
 def sqrt(self):
  if not self.c>0:raise Unresolved('analytic_majorant_base')
  c=self.c.sqrt();C=cv(lo(self.c));v=self.u/C
  if not pos(1-v):raise Unresolved('analytic_majorant_domain')
  return Major(c,v/(1+(1-v).sqrt())*cv(aabs(c)))
 def log(self):
  if not self.c>0:raise Unresolved('analytic_majorant_base')
  v=self.u/cv(lo(self.c))
  if not pos(1-v):raise Unresolved('analytic_majorant_domain')
  return Major(self.c.log(),-log1p(-v))
 def sin(self):
  u=self.u;e=u.exp();f=(-u).exp()
  c=self.c.sin();d=self.c.cos()
  return Major(c,((e+f)/2-1)*cv(aabs(c))+((e-f)/2)*cv(aabs(d)))

def coeffnorms(ps,k):return sum((aabs(x[k])for x in ps),Q(0))
def mass(ps,first=0,integrated=False):
 return sum((coeffnorms(ps,k)/(k+1 if integrated else 1)for k in range(first,max(map(len,ps),default=0))),Q(0))
def poly_eval(p,x):
 v=x*0
 for a in reversed(p.coeffs()):v=v*x+a
 return v
def compose(F,t,ys,M):
 ctx.cap=M+1
 ts=arb_series(t.coeffs(),prec=M+1)
 Y=tuple(arb_series(p.coeffs(),prec=M+1)for p in ys)
 v=F.P.ball(ts,Y)
 if not all(finite(x)for x in v):raise Unresolved('signed_composition_nonfinite')
 return tuple(arb_poly([F.AP.fc(x,k)for k in range(M+1)])for x in v)

class AnalyticComposition:
 def __init__(self,F,t,ys,M):
  self.F=F;self.M=M
  # Fixed exact dyadic coefficient majorants, same for scalar and series.
  ps=(t,)+tuple(ys);self.base=tuple(p[0]for p in ps)
  self.pcoef=tuple([Q(0)]+[aabs(p[k])for k in range(1,len(p))]for p in ps)
  self.loads=tuple(sum(p,Q(0))for p in self.pcoef)
  self.val=self.eval(tuple(cv(x)for x in self.loads))
  ctx.cap=M+1
  poly=self.eval(tuple(arb_series([cv(q)for q in v],prec=M+1)for v in self.pcoef))
  assert isinstance(poly,arb_series)and finite(poly)and poly[0].contains(0)
  self.poly=poly
  self.C=max(Q(0),hi(self.val-S.summ(poly[k]for k in range(M+1))))
 def eval(self,loads):
  try:
   m=[Major(c,v)for c,v in zip(self.base,loads)];zero=loads[0]*0
   a=self.F.AP.Ops(lambda n,d:Major(cv(Q(n,d)),zero),lambda x:x.exp(),lambda x:x.sqrt(),lambda x:x.sin(),lambda x:x.log())
   v=self.F.AP.field(self.F.key,m[0],tuple(m[1:]),a)
   g=sum((x.u for x in v),zero)
   if not finite(g):raise Unresolved('analytic_majorant_nonfinite')
   return g
  except (ValueError,ZeroDivisionError)as e:raise Unresolved('analytic_majorant_domain')from e
 def difference(self,delta,gradient=False):
  if not delta:return Q(0)
  # Clock is exactly known, no time perturbation.
  w=(self.loads[0],)+tuple(x+delta for x in self.loads[1:])
  v=self.eval(tuple(cv(x)for x in w))
  full=max(Q(0),hi(v-self.val))
  if not gradient:return full
  ctx.cap=2;D=Q(0)
  for j in range(1,len(w)):
   u=self.eval(tuple(arb_series([cv(x),arb(int(i==j))],prec=2)for i,x in enumerate(w)))
   D=max(D,hi(u[1]))
  return min(full,delta*D)

SUBS=(4,8,16)
def box(a,b):return S.abs_interval(a,b)
def remainder(F,t,ys,M):
 # Taylor theorem: derivative/(M+1)! evaluated on real subintervals.
 for n in SUBS:
  try:
   C=Q(0);ctx.cap=M+2
   for j in range(n):
    u=arb_series([box(Q(j,n),Q(j+1,n)),arb(1)],prec=M+2)
    v=F.P.ball(poly_eval(t,u),tuple(poly_eval(p,u)for p in ys))
    if not all(finite(x)for x in v):raise Unresolved('real_remainder_nonfinite')
    C=max(C,sum((aabs(F.AP.fc(x,M+1))for x in v),Q(0)))
   return C,n
  except (ArithmeticError,ValueError,ZeroDivisionError):pass
 raise Unresolved('real_remainder_domain')

def lipschitz(F,t,ys,delta):
 # An l1 state tube is contained in the component box enlarged by delta.
 # The induced l1 matrix norm is the maximum absolute column sum.
 for n in SUBS:
  try:
   L=Q(0);ctx.cap=2;d=len(ys)
   for j in range(n):
    u=box(Q(j,n),Q(j+1,n));tt=poly_eval(t,u)
    Y=tuple(poly_eval(p,u)+box(-delta,delta)for p in ys)
    for col in range(d):
     v=F.P.ball(arb_series([tt],prec=2),tuple(arb_series([x,arb(int(i==col))],prec=2)for i,x in enumerate(Y)))
     if not all(finite(x)for x in v):raise Unresolved('real_lipschitz_nonfinite')
     L=max(L,sum((aabs(F.AP.fc(x,1))for x in v),Q(0)))
   return L,n
  except (ArithmeticError,ValueError,ZeroDivisionError):pass
 raise Unresolved('real_lipschitz_domain')

def cert_flow(F,t,Y,K,N,M,kind):
 H=F.H
 if kind.startswith('analytic'):
  gradient=kind=='analyticGradient'
  D=AnalyticComposition(F,t,Y,M);C=D.C;V=H*(mass(K,N,True)+C/(M+2))
  # Search only for a proved supersolution; no empirical fitting.
  if not V:U=Q(0);pert=Q(0)
  else:
   U=None
   for j in range(1,13):
    x=V*2**j;d=D.difference(x,gradient);q=V+H*d/(N+2)
    if q<=x:U=q;break
   if U is None:raise Unresolved('analytic_flow_supersolution')
   for j in range(4):
    q=V+H*D.difference(U,gradient)/(N+2)
    if q<=U:U=q
   pert=H*D.difference(U,gradient)/(N+2)
  return dict(kind=kind,C=C,V=V,U=U,pert=pert,comp=H*C/(M+2))
 C,n=remainder(F,t,Y,M);V=H*(mass(K,N,True)+C/(M+2))
 L0,l0n=lipschitz(F,t,Y,Q(0));gamma=H*L0/(N+2)
 if gamma>=1:raise Unresolved('real_weighted_gamma')
 U0=2*V/(1-gamma);L,ln=lipschitz(F,t,Y,U0);gamma=H*L/(N+2)
 if gamma>=1 or V+gamma*U0>U0:raise Unresolved('real_weighted_supersolution')
 U=V/(1-gamma);assert U<=U0
 # Like-for-like standard integrated residual + unweighted Gronwall.
 G0=2*V*hi(cv(H*L0).exp());G=None
 try:
  LG,_=lipschitz(F,t,Y,G0);g=V*hi(cv(H*LG).exp())
  if g<=G0:G=g
 except Unresolved:pass
 return dict(kind=kind,C=C,V=V,U=U,pert=H*L*U/(N+2),comp=H*C/(M+2),
    L=L,gamma=gamma,remainderSub=n,lipschitzSub=ln,gronwall=G)

def cert_stages(F,A,b,stage_data,N,M,kind):
 H=F.H;eps=[];P=[];C=[]
 for row,(t,Y,K)in zip(A,stage_data):
  delta=H*sum((aabs(a)*v for a,v in zip(row,eps)),Q(0))
  if kind.startswith('analytic'):
   D=AnalyticComposition(F,t,Y,M);c=D.C;k=D.difference(delta,kind=='analyticGradient')
  else:
   c,_=remainder(F,t,Y,M);L,_=lipschitz(F,t,Y,delta);k=L*delta
  eps.append(mass(K,N)+c+k);P.append(k);C.append(c)
 return dict(pert=H*sum((aabs(w)*v for w,v in zip(b,P)),Q(0)),
             comp=H*sum((aabs(w)*v for w,v in zip(b,C)),Q(0)))
