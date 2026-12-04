"""Unexpanded native fourth donor pair divided by its three-clock polynomial."""
from pathlib import Path
import sys,os,hashlib
from math import comb
root=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent));sys.path.insert(0,str(root/'sdirk-eight-width-ten-global-tableau-count'))
import source as s
import literal as independent
C=s.C;g,u,v=C.gens()
A=s.add;M=s.mul;S=s.sc
one=C.constant(1);zero=C.constant(0)
def val(a,x):
 q=[zero]
 for t in reversed(a):q=A(M(q,x),[t])
 return q
def inputs(v):
 beta=1+2*v-v*v;k=4*v-beta*(2-v);j=4*v**3-12*v*v+3*v+2;n=-beta*j;common=k*beta*n;e=2*(g*v)**2*common
 ga=[one,-20*one,90*one,-140*one,70*one]
 pts=[g*(1+i*v)for i in range(3)];sg=[sum(t*x**i for i,t in enumerate(ga))for x in pts]
 def coef(values):
  z,w,t=values;q=4*w-3*z-t;r=t-2*w+z;h=g*v
  # quartic interpolation in the *actual* coordinate y; reverse composes with y=1-gX.
  return [2*z*h*h-q*h*g+r*g*g,q*h-2*r*g,r]
 pf=coef([a*b for a,b in zip((common,k*n,k*k*beta),sg)]); df=coef([common,common*beta,beta*n*n])
 N=S([(v-2)*(4*v*v+v-2),3*(v-1)*(v*v+3*v-2),-3*v*(v-2)*(2*v-1),(v-2)*(v-1)**2],beta)
 D=[N[0],v**5-6*v**4+8*v**3+8*v*v-3*v-2]
 # Canonical X=1+H, rather than H; no fourth clock is evaluated here.
 nh=val(N,[-one,one]);dh=val(D,[-one,one]);xg=[zero,g]
 # val() returns exact algebraic value including a harmless trailing zero; trim.
 def trim(p):
  while p and p[-1].is_zero():p.pop()
  return p
 nh,dh,sgg,pf,df=map(trim,(nh,dh,val(ga,xg),val(pf,xg),val(df,xg)))
 phi=M(M([-one,one],[-one-v,one]),[-one-2*v,one])
 f0=trim(s.sub(S(M(sgg,M(dh,dh)),e),M(pf,M(nh,dh))))
 f1=trim(s.sub(M(df,M(nh,dh)),S(M(nh,nh),e)))
 return tuple(s.div(f,phi) for f in (f0,f1))
A0,A1=inputs(u);B0,B1=s.local(g,u);b=1+2*u-u*u;K=2*g*g*u*u*b*b
assert len(A0)==len(A1)==len(B0)==len(B1)==4
assert A0==S(B0,K) and A1==S(B1,K)
C0,C1=independent.actual_local();assert C0==B0 and C1==B1
print('signed native/proper local common factor: +2*g^2*u^2*beta(u)^2')
print('primitive native coefficients (g,u degrees, term count)')
for a in (A0,A1): print([(tuple(p.degrees()[:2]),len(p.to_dict())) for p in a])
def digest(p):return hashlib.sha256(repr(sorted((tuple(map(int,k)),int(v)) for k,v in p.to_dict().items())).encode()).hexdigest()
for i,ls in enumerate((B0,B1)): print('canonical K'+str(i)+'-coefficient digests:',*[digest(t) for t in ls])
print('all eight coefficients equal both the archived integration and independent three-tap determinant constructions; no rank, fourth slope or collision guard divided')
