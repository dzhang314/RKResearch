"""Linear and shifted linear moment tests for the final pure-forward placement."""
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
def check(a,x,y,t,u,s1,s2,tau_pair=None):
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
 eq=[Fa*D6(x)-Fx*D6(a),F1*D6(x)-Fx*d1,Fa*d1-F1*D6(a)]
 if tau_pair is not None:
  n,d=tau_pair
  eq.append(Fa*(a*d-n)*D5f(x)-Fx*(x*d-n)*D5f(a))
 return eq
def cubic_reads(a,x,y,t,u,s1,s2):
 # Reconstruct the scaled quadratic from either complete-right derivative.
 # The cubic dependence requires proportional evaluations on all split roots.
 L=(1-x)*(1-y)*(1-t)*(1-u)
 Lp=peval(der(polyroots(x,y,t,u)),1)
 D61=coeff(F(1)-F(15,13)+F(45,143)-F(5,429))
 D6p1=coeff(F(6)-F(60,13)+F(90,143))
 A0=L*(-D61);A1=L*(-D6p1)+Lp*D61
 eq=[]
 for z,dt in [(t,(t-x)*(t-y)*(t-u)),(u,(u-x)*(u-y)*(u-t))]:
  N=-L*L*D6p(z)-dt*(A0+A1*(z-1));E=dt*(z-1)*(z-1)
  d=L*L*E
  rows=[]
  for r in [-1,s1,s2]:
   R=r-1
   Q=(A0+A1*R)*E+N*R*R;Qp=A1*E+2*N*R
   # evaluate the derivative using factored B; no quotient by a clock difference
   B1=(r-y)*(r-t)*(r-u)
   B1p=(r-t)*(r-u)+(r-y)*(r-u)+(r-y)*(r-t)
   Kp=(B1+(r-x)*B1p)*Q+(r-x)*B1*Qp
   rows.append(((r-x)*Q*(r-t)*(r-u),Kp+d*D6p(r)))
  for (A,B),(C,D) in it.combinations(rows,2):eq.append(A*D-B*C)
 return eq
def initgauss(bracket):
 c=[F(429,16),F(0),F(-693,16),F(0),F(315,16),F(0),F(-35,16),F(0)]
 nodes=bracket(c)
 out=[]
 for z in nodes:
  d=coeff(F(3003,16))*z*z*z*z*z*z-coeff(F(3465,16))*z*z*z*z+coeff(F(945,16))*z*z-coeff(F(35,16))
  e=(1-z*z)*d*d
  assert e.l>0
  W=I(np.nextafter(2/e.h,-np.inf),np.nextafter(2/e.l,np.inf))
  out.append((z,W))
 return out
gauss=initgauss(core['pole_brackets'])
def primitive(a,x,y,t,u,s1,s2,tau=None,tau_pair=None):
 # W=eta' W0+c W1, no pivot by a small clock difference.
 B0=polyroots(x,y,t,u);L=(1-x)*(1-y)*(1-t)*(1-u)
 Lp=peval(der(B0),1)
 D61=coeff(F(1)-F(15,13)+F(45,143)-F(5,429))
 D6p1=coeff(F(6)-F(60,13)+F(90,143))
 A0=L*(-D61);A1=L*(-D6p1)+Lp*D61
 rows=[]
 for z,dt in [(t,(t-x)*(t-y)*(t-u)),(u,(u-x)*(u-y)*(u-t))]:
  rows.append([dt*(A0+A1*(z-1))+L*L*D6p(z),dt*(z-1)*(z-1)])
 # exact seven-point Gauss-Legendre quadrature, degree <=13.
 A,C,D,E=a+1,2,s1+1,s2+1
 e1=A+C+D+E;e2=A*C+A*D+A*E+C*D+C*E+D*E
 e3=A*C*D+A*C*E+A*D*E+C*D*E;e4=A*C*D*E
 qs=[[0,0] for j in range(7)]
 for zi,wi in gauss:
  z=H(zi) if 'H' in globals() else zi
  Y=z+1
  Fv=Y*Y*((((10*Y-12*e1)*Y+15*e2)*Y-20*e3)*Y+30*e4)
  factors=[z-1,z-a,z+1,z-s1,z-s2]
  Gv=1
  for v in factors:Gv=Gv*v
  factors+= [z-x,z-y]
  DG=1
  for v in factors:DG=DG*v
  DGp=0
  for i in range(7):
   q=1
   for j,v in enumerate(factors):
    if i!=j:q=q*v
   DGp=DGp+q
  Bv=(z-x)*(z-y)*(z-t)*(z-u)
  W0=Bv*(A0+A1*(z-1))+L*L*D6(z)
  W1=Bv*(z-1)*(z-1)
  for j,q in enumerate([Fv,Fv*z,Gv,Gv*z,Gv*z*z,DGp,DG+z*DGp]):
   qs[j][0]=qs[j][0]+q*W0*wi
   qs[j][1]=qs[j][1]+q*W1*wi
 rows+=qs
 eq=[]
 for i,j in it.combinations(range(len(rows)),2):
  eq.append(rows[i][0]*rows[j][1]-rows[i][1]*rows[j][0])
 return eq
def shifted(a,x,y,t,u,s1,s2,tau=None,tau_pair=None):
 # (Z-tau)W/kappa = B0 V + D5, with V cubic.
 B0=polyroots(x,y,t,u);L=(1-x)*(1-y)*(1-t)*(1-u);Lp=peval(der(B0),1)
 D51=coeff(F(1)-F(10,11)+F(5,33));D5p1=coeff(F(5)-F(30,11)+F(5,33))
 A0=L*(-D51);A1=L*(-D5p1)+Lp*D51
 def D5p(z):return ((5*z*z-coeff(F(30,11)))*z*z+coeff(F(5,33)))
 rows=[]
 for z,dt in [(t,(t-x)*(t-y)*(t-u)),(u,(u-x)*(u-y)*(u-t))]:
  R=z-1
  n,d=(tau,1) if tau_pair is None else tau_pair
  S=z*d-n
  rows.append([S*(dt*(A0+A1*R)+L*L*D5p(z))-L*L*D5f(z)*d,S*dt*R*R,S*dt*R*R*R])
 def W(z):
  Bv=(z-x)*(z-y)*(z-t)*(z-u);R=z-1
  return [Bv*(A0+A1*R)+L*L*D5f(z),Bv*R*R,Bv*R*R*R]
 if tau_pair is None:rows.append(W(tau))
 else:
  n,d=tau_pair;R=n-d
  Bn=(n-x*d)*(n-y*d)*(n-t*d)*(n-u*d)
  P5=n*(n*n*n*n-n*n*d*d*coeff(F(10,11))+d*d*d*d*coeff(F(5,33)))
  rows.append([Bn*(A0*d+A1*R)*d*d+L*L*P5*d*d,Bn*R*R*d,Bn*R*R*R])
 A,C,D,E=a+1,2,s1+1,s2+1
 e1=A+C+D+E;e2=A*C+A*D+A*E+C*D+C*E+D*E
 e3=A*C*D+A*C*E+A*D*E+C*D*E;e4=A*C*D*E
 qs=[[0,0,0] for j in range(4)]
 for z,wi in gauss:
  z=H(z) if 'H' in globals() else z
  Y=z+1;Fv=Y*Y*((((10*Y-12*e1)*Y+15*e2)*Y-20*e3)*Y+30*e4)
  Gv=(z-1)*(z-a)*(z+1)*(z-s1)*(z-s2)
  w=W(z)
  factors=[z-1,z-a,z+1,z-s1,z-s2,z-x,z-y]
  DGp=0
  for i in range(7):
   q=1
   for j,v in enumerate(factors):
    if i!=j:q=q*v
   DGp=DGp+q
  for j,q in enumerate([Fv,Gv,z*Gv,DGp]):
   for k in range(3):qs[j][k]=qs[j][k]+q*w[k]*wi
 rows+=qs
 eq=[]
 for i,j,k in it.combinations(range(len(rows)),3):
  a,b,c=rows[i];d,e,f=rows[j];g,h,l=rows[k]
  eq.append(a*(e*l-f*h)-b*(d*l-f*g)+c*(d*h-e*g))
 return eq
def sc_values(vals,tau):
 eq=check(*vals,tau_pair=(tau,1))
 keep=np.ones(len(eq[0].l),bool)
 for e in eq:keep &= ~e.nz()
 if not keep.any():return keep
 # preserve full subset indexing
 vv=[I(v.l[keep],v.h[keep]) for v in vals]
 ok=np.ones(len(vv[0].l),bool)
 for e in cubic_reads(*vv):ok &= ~e.nz()
 if ok.any():
  ww=[I(v.l[ok],v.h[ok]) for v in vv]
  rest=np.ones(len(ww[0].l),bool)
  for e in shifted(*ww,tau=tau):rest &= ~e.nz()
  ok[ok]=rest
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
 p=runpy.run_path(str(B/'check-dirk14-outer-projective.py'));r=p['run'];H,I,coeff,inner,poles=[p[k] for k in ('H','I','coeff','inner','poles')];gauss=initgauss(p['bracket'])
 import sympy as s
 u,v=s.symbols('u v');A=lambda q:1-s.Rational(15,13)*q**2+s.Rational(45,143)*q**4-s.Rational(5,429)*q**6
 D=lambda q:1-s.Rational(10,11)*q**2+s.Rational(5,33)*q**4
 sign=1 if mode=='negative' else -1
 common=v-u if sign==1 else 1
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
  N,D=[H(evalpoly(q,H.U,H.V)) for q in nd]
  def cl(j):return H(I(lo[j],hi[j]),(j==6).astype(int),(j==(5 if same else 0)).astype(int))
  def one(ref):
   def fn(j):return -cl(6-j) if ref else cl(j)
   vals=[fn(alloc[ids][:,i]) for i in range(7)]
   eq=check(*vals,tau_pair=(-N if ref else N,D));keep=np.ones(len(ids),bool)
   for e in eq:keep &= ~e.nz()
   if not keep.any():return ids[keep]
   vv=[H(I(v.i.l[keep],v.i.h[keep]),np.broadcast_to(v.e,keep.shape)[keep],np.broadcast_to(v.f,keep.shape)[keep]) for v in vals]
   ok=np.ones(len(vv[0].i.l),bool)
   def restrict(v,mask):return H(I(v.i.l[mask],v.i.h[mask]),np.broadcast_to(v.e,mask.shape)[mask],np.broadcast_to(v.f,mask.shape)[mask])
   for e in cubic_reads(*vv):ok &= ~e.nz()
   if ok.any():
    ww=[restrict(v,ok) for v in vv]
    rest=np.ones(len(ww[0].i.l),bool)
    for e in primitive(*ww):rest &= ~e.nz()
    if rest.any():
     rr=[restrict(v,rest) for v in ww]
     last=np.ones(len(rr[0].i.l),bool)
     for e in shifted(*rr,tau_pair=(-N if ref else N,D)):last &= ~e.nz()
     rest[rest]=last
    ok[ok]=rest
   keep[keep]=ok
   return ids[keep]
  return np.union1d(one(False),one(True))
 r.__globals__['screen']=sc;r.__globals__['alloc']=alloc
 sys.exit(bool(r(depth,mode)))
