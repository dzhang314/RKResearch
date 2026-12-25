"""Pure-forward origin-split, terminal-right placement."""
import runpy,sys,itertools as it
from pathlib import Path
from fractions import Fraction as F
import numpy as np
B=Path(__file__).resolve().parent
core=runpy.run_path(str(B/'check-dirk14-real-hull-refined.py'))
I,coeff,poles,D5,pol=[core[k] for k in ('I','coeff','poles','D5','pol')]
alloc=np.array([(*q,*pr,*sorted(set(range(7))-set(q)-set(pr))) for q in it.permutations(range(7),3) for pr in it.combinations(sorted(set(range(7))-set(q)),2)])
# roles a,x,y,t,u,s1,s2. Pair of right completes is unordered.
assert len(alloc)==1260
def es3(a,b,c):return a+b+c,a*b+a*c+b*c,a*b*c
def mulpoly(A,B):
 out=[0]*(len(A)+len(B)-1)
 for i,a in enumerate(A):
  for j,b in enumerate(B):out[i+j]=out[i+j]+a*b
 return out
def addpoly(A,B):
 return [(A[i] if i<len(A) else 0)+(B[i] if i<len(B) else 0) for i in range(max(len(A),len(B)))]
def peval(A,z):
 q=A[-1]
 for c in reversed(A[:-1]):q=q*z+c
 return q
def der(A):return [i*a for i,a in enumerate(A) if i]
def polyroots(*r):
 q=[1]
 for z in r:q=mulpoly(q,[-z,1])
 return q
def D6(z):
 r=z-poles[0]
 for p in poles[1:]:r=r*(z-p)
 return r
def D5f(z):
 q=z
 for c in D5[2:]:q=q*z+coeff(c)
 return q
def D6p(z):
 # exact derivative polynomial
 q=6*z
 for i,c in enumerate([F(-60,13),F(0),F(90,143),F(0)]):q=q*z+coeff(c)
 return q
def check(a,x,y,t,u,s1,s2):
 # forward correction at complete labels a,1 and middle x
 A,B,C,D=a+1,2,s1+1,s2+1
 E1=A+B+C+D;E2=A*B+A*C+A*D+B*C+B*D+C*D
 E3=A*B*C+A*B*D+A*C*D+B*C*D;E4=A*B*C*D
 def J(z):
  Y=z+1
  return Y*Y*((((10*Y-12*E1)*Y+15*E2)*Y-20*E3)*Y+30*E4)
 def at(Y,s):
  u,v,w=es3(*s)
  return Y*Y*Y*((-2*Y+3*u)*Y*Y-5*v*Y+10*w)
 Fa,F1,Fx=at(A,[B,C,D]),at(B,[A,C,D]),J(x)
 d1=coeff(F(1)-F(15,13)+F(45,143)-F(5,429))
 # avoid I * H ordering by always starting dynamic term
 return [Fa*D6(x)-Fx*D6(a),F1*D6(x)-Fx*d1,Fa*d1-F1*D6(a)]
def primitive(a,x,y,t,u,s1,s2,tau=None,tau_pair=None):
 B0=polyroots(x,y,t,u)
 dt=(t-x)*(t-y)*(t-u);du=(u-x)*(u-y)*(u-t)
 L=(1-x)*(1-y)*(1-t)*(1-u)
 Lp=peval(der(B0),1)
 D61=coeff(F(1)-F(15,13)+F(45,143)-F(5,429))
 D6p1=coeff(F(6)-F(60,13)+F(90,143))
 A0=L*(-D61);A1=L*(-D6p1)+Lp*D61
 Nt=-D6p(t)*L*L-dt*(A0+A1*(t-1));Dt=dt*(t-1)*(t-1)
 Nu=-D6p(u)*L*L-du*(A0+A1*(u-1));Du=du*(u-1)*(u-1)
 eq=[Nt*Du-Nu*Dt]
 D6pc=[F(0),F(90,143),F(0),F(-60,13),F(0),F(6)]
 P=polyroots(-1,s1,s2);pr=polyroots(t,u)
 G=polyroots(1,a,-1,s1,s2)
 Fp=[60//(i+1)*q for i,q in enumerate(G)]
 F0=-sum((-1)**(i+1)*q for i,q in enumerate(Fp))
 Fpoly=[F0]+Fp
 def moment(q,j=0):
  res=0
  for i,c in enumerate(q):
   if (i+j)%2==0:res=res+c*coeff(F(2,i+j+1))
  return res
 for N,D in [(Nt,Dt),(Nu,Du)]:
  Q=[A0*D-A1*D+N,A1*D-2*N,N];d=L*L*D
  K=mulpoly(B0,Q);Kp=der(K)
  D6c=[F(-5,429),F(0),F(45,143),F(0),F(-15,13),F(0),F(1)]
  W=[k+d*coeff(c) for k,c in zip(K,D6c)]
  FW=mulpoly(Fpoly,W);GW=mulpoly(G,W)
  eq += [moment(FW,j) for j in (0,1)]+[moment(GW,j) for j in (0,1,2)]
  H=[-k-d*coeff(c) for k,c in zip(Kp,D6pc)]
  h=[0]*4
  for i in range(3,-1,-1):
   h[i]=H[i+2];H[i+1]=H[i+1]-h[i]*pr[1];H[i]=H[i]-h[i]*pr[0]
  M=mulpoly([-x,1],Q)
  for i,j,k in it.combinations(range(4),3):
   eq.append(M[i]*(h[j]*P[k]-h[k]*P[j])-M[j]*(h[i]*P[k]-h[k]*P[i])+M[k]*(h[i]*P[j]-h[j]*P[i]))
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
