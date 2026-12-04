from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/
        'erk12-nineteen-protected-four-four-nonneutral-stationary-binary-exclusion'))
from ring import *

def run(a0,mu,case,tmod,z0):
 X=configure(tmod);a=E(a0);mun=[E(v) for v in mu];rawp=P(monic(mu));free=E(z0)
 if case=='first-spare':
  t=a/2;sig=t;vs=E(1);scale=rawp(free)/((free/t)**2*(2-free/t))
  p=rawp/scale;H=(p-(X/t)**2*(2-X/t)).mon()
  D2=H.idiv(X-free)
  z0=X**2*(X-a)**2
 elif case=='distinct-spare':
  t=a/2;p=rawp/rawp(t);z=E(T)
  D2=(X-t)*(X-z);sig=free;vs=(sig/t)**2*(2-sig/t)
  z0=X**2*(X-a)**2
 elif case=='repeat-spare':
  t=a/2;p=rawp/rawp(t);sig=free
  D2=(X-t)*(X-sig);vs=E(0)
  z0=D2*X*(X-a)
 else:
  t=free;p=rawp/rawp(t);D2=(X-t)*(X-2*t);sig=2*t;vs=E(0)
  z0=D2*X*(X-a)
 F=[]
 for i in range(3):
  N=D2*(X-a)*X**i; q=interp([(E(0),N(E(0))/p(E(0))),(a,E(0)),(sig,(N(sig)/(p(sig)-vs) if case in ['first-spare','distinct-spare'] else E(0)))])
  F.append(Ji(N-p*q))
 F0=Ji(z0);F2=Ji(F0);assert F0(a);F0(a).inv()
 coeffs=[interp([(v,E(int(i==j))) for j,v in enumerate(mun)]) for i in range(3)]
 G=[-rawp.idiv(X-v) for v in mun]
 H0a=sum((l(a)*F0(u)/D2(u)*g for l,u,g in zip(coeffs,mun,G)),P())
 pts=mun+[a]
 defs=[[f(u) for u in pts] for f in [F2,*F]]
 raw=[[P(d) for d in defs[0]],[d-X*c for d,c in zip(defs[2],defs[1])],[d-X**2*c for d,c in zip(defs[3],defs[1])]]
 cf=[]
 for omit,u in enumerate(pts):
  aa,bb,cc=[[v for j,v in enumerate(row) if j!=omit] for row in raw]
  dd=aa[0]*(bb[1]*cc[2]-bb[2]*cc[1])-aa[1]*(bb[0]*cc[2]-bb[2]*cc[0])+aa[2]*(bb[0]*cc[1]-bb[1]*cc[0])
  den=E((-1)**omit)
  for j,v in enumerate(pts):
   if j!=omit:den*=u-v
  cf.append(dd*den)
 ns=[cf[i]*D2(u)*(u-X) for i,u in enumerate(mun)]
 ma=cf[3]*F0(a)*rawp
 aa,bb,cc=ns;u,v,w=mun
 cand=aa*bb*(u-v)+bb*cc*(v-w)+cc*aa*(w-u)
 i,j=0,1
 u,v=mun[i],mun[j];aa,bb=ns[i],ns[j]
 bound=H0a*aa*bb*(u-v)+ma*(bb*(v-a)+aa*(a-u))
 if cand.d()==6:cand.c[-1].inv()
 return (cand.d(),bound.d(),cand.gcd(bound).d())
