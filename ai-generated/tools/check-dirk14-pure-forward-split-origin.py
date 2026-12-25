"""Pure-forward origin-split, terminal-right placement."""
import runpy,sys,itertools as it
from pathlib import Path
from fractions import Fraction as F
import numpy as np
B=Path(__file__).resolve().parent
core=runpy.run_path(str(B/'check-dirk14-real-hull-refined.py'))
I,coeff,poles,D5,pol=[core[k] for k in ('I','coeff','poles','D5','pol')]
alloc=np.array([(*q,*sp,*sorted(set(range(7))-set(q)-set(sp))) for q in it.permutations(range(7),3) for sp in it.combinations(sorted(set(range(7))-set(q)),2)])
assert len(alloc)==1260
def es3(a,b,c):return a+b+c,a*b+a*c+b*c,a*b*c
def check(t,x,y,s1,s2,a,b):
 p2=1-s1-s2;p1=s1*s2-s1-s2;p0=s1*s2
 n2=-1-t-x;n1=t+x+x*t;n0=-x*t
 L=[6*(p2-n2),6*(p1-n1),6*(p0-n0)]
 R=[2*t+x-5*y+2,-3*t*x+3*t*y-4*t+4*x*y-3*x+3*y,-2*t*x*y+5*t*x-t*y-2*x*y]
 eq=[L[i]*R[j]-L[j]*R[i] for i,j in it.combinations(range(3),2)]
 return eq
def primitive(t,x,y,s1,s2,a,b,tau=None,tau_pair=None):
 A,B,C,D=a+1,b+1,s1+1,s2+1
 E1=A+B+C+D
 E2=A*B+A*C+A*D+B*C+B*D+C*D
 E3=A*B*C+A*B*D+A*C*D+B*C*D
 E4=A*B*C*D
 def J(z):
  Y=z+1
  return Y*Y*((((10*Y-12*E1)*Y+15*E2)*Y-20*E3)*Y+30*E4)
 def at(Y,s):
  u,v,w=es3(*s)
  return Y*Y*Y*((-2*Y+3*u)*Y*Y-5*v*Y+10*w)
 def D6(z):
  r=z-poles[0]
  for p in poles[1:]:r=r*(z-p)
  return r
 Fa,Fb,Fx=at(A,[B,C,D]),at(B,[A,C,D]),J(x)
 def P5(z):
  q=z
  for c in D5[2:]:q=q*z+coeff(c)
  return q
 Pa,Pb,Px=P5(a),P5(b),P5(x)
 eq=[Fa*D6(x)-Fx*D6(a),Fb*D6(x)-Fx*D6(b),
     Fa*Fb*(b-a)*Px+Fb*Fx*(x-b)*Pa+Fx*Fa*(a-x)*Pb]
 if tau is not None:eq += [Fa*(a-tau)*Px-Fx*(x-tau)*Pa,Fb*(b-tau)*Px-Fx*(x-tau)*Pb]
 if tau_pair is not None:
  n,d=tau_pair
  eq += [Fa*(a*d-n)*Px-Fx*(x*d-n)*Pa,Fb*(b*d-n)*Px-Fx*(x*d-n)*Pb]
 return eq
def sc_values(vals,tau):
 eq=check(*vals)
 keep=np.ones(len(eq[0].l),bool)
 for e in eq:keep &= ~e.nz()
 if not keep.any():return keep
 # preserve full subset indexing
 vv=[I(v.l[keep],v.h[keep]) for v in vals]
 ok=np.ones(len(vv[0].l),bool)
 for e in primitive(*vv,tau=tau):ok &= ~e.nz()
 keep[keep]=ok
 return keep
def screen(box,ids,lo,hi):
 def one(ref):
  if ref:l,h=-hi[::-1],-lo[::-1]
  else:l,h=lo,hi
  q=alloc[ids]
  vals=[I(l[q[:,i]],h[q[:,i]]) for i in range(7)]
  tau=I(coeff(box[0]).l,coeff(box[1]).h)
  return ids[sc_values(vals,-tau if ref else tau)]
 return np.union1d(one(False),one(True))
mode=sys.argv[1];depth=int(sys.argv[2])
if mode in ('zero','wide8','full'):
 core['screen'].__globals__['screen_enclosed']=screen
 core['run'].__globals__['alloc']=alloc
 sys.exit(bool(core['run'](depth,mode)))
if mode in ('right','triple','tail'):
 f={'right':'check-dirk14-negative-right-pair.py','triple':'check-dirk14-negative-triple-pair.py','tail':'check-dirk14-negative-triple-pair.py'}[mode]
 p=runpy.run_path(str(B/f));r=p['run'] if mode=='right' else p['run_full' if mode=='triple' else 'run_tail']
 r.__globals__['screen']=screen;r.__globals__['alloc']=alloc
 sys.exit(bool(r(depth) if mode=='right' else r(depth,int(sys.argv[3]))))
if mode in ('combined','negative'):
 p=runpy.run_path(str(B/'check-dirk14-outer-projective.py'));r=p['run'];H,I,coeff,inner,poles=[p[k] for k in ('H','I','coeff','inner','poles')]
 import sympy as s
 u,v=s.symbols('u v');A=lambda q:1-s.Rational(15,13)*q**2+s.Rational(45,143)*q**4-s.Rational(5,429)*q**6
 D=lambda q:1-s.Rational(10,11)*q**2+s.Rational(5,33)*q**4
 sign=1 if mode=='negative' else -1
 common=v-u if sign==1 else v+u
 if sign==-1:common=1 # numerator not divisible by u+v; use denominator only shared nonzero factors.
 n=sign*(v*v*D(v)*A(u)-u*u*D(u)*A(v));d=u*v*(sign*v*D(v)*A(u)-u*D(u)*A(v))
 nd=[s.Poly(s.cancel(q/common),u,v) for q in (n,d)]
 def evalpoly(q,U,V):
  up=[I(1)];vp=[I(1)]
  for _ in range(q.degree(u)):up.append(up[-1]*U)
  for _ in range(q.degree(v)):vp.append(vp[-1]*V)
  r=I(0)
  for (i,j),c in q.terms():r=r+up[i]*vp[j]*coeff(F(c))
  return r
 def sc(box,ids,same=False):
  a,b,c,d=box
  if same:ilo,ihi=inner(b,d,True)[0],inner(a,c,True)[1];lo=np.r_[ilo,1,1];hi=np.r_[ihi,1,1]
  else:ilo,ihi=inner(b,c)[0],inner(a,d)[1];lo=np.r_[-1,ilo,1];hi=np.r_[-1,ihi,1]
  H.U=I(coeff(a).l,coeff(b).h);H.V=I(coeff(c).l,coeff(d).h);H.powers={}
  taupair=[evalpoly(q,H.U,H.V) for q in nd]
  def cl(j):return H(I(lo[j],hi[j]),(j==6).astype(int),(j==(5 if same else 0)).astype(int))
  def one(ref):
   def fn(j):return -cl(6-j) if ref else cl(j)
   vals=[fn(alloc[ids][:,i]) for i in range(7)]
   eq=check(*vals);keep=np.ones(len(ids),bool)
   for e in eq:keep &= ~e.nz()
   if not keep.any():return ids[keep]
   vv=[H(I(v.i.l[keep],v.i.h[keep]),np.broadcast_to(v.e,keep.shape)[keep],np.broadcast_to(v.f,keep.shape)[keep]) for v in vals]
   ok=np.ones(len(vv[0].i.l),bool)
   for e in primitive(*vv,tau_pair=taupair):ok &= ~e.nz()
   keep[keep]=ok
   return ids[keep]
  return np.union1d(one(False),one(True))
 r.__globals__['screen']=sc;r.__globals__['alloc']=alloc
 sys.exit(bool(r(depth,mode)))
