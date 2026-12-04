from ring import *

def run(a0,mu,case,tmod):
 X=configure(tmod);a=E(a0);mun=[E(v) for v in mu];rawp=P(monic(mu))
 if case=='A':
  t=a/2;scale=-rawp(a)/4;p=rawp/scale
  HH=(p-(X/t)**2*(2-X/t)).mon()
  D2=HH.idiv(X-E(T))
  sig=t;vs=E(1)
  z0=X**2*(X-a)**2
 else:
  t=E(T);p=rawp/rawp(t);D2=(X-t)*(X-2*t)
  sig=2*t;vs=E(-4)
  z0=D2*X*(X-a)
 F=[]
 for i in range(3):
  N=D2*(X-a)*X**i; q=interp([(E(0),N(E(0))/p(E(0))),(a,E(0)),(sig,N(sig)/(p(sig)-vs))])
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
 guard=p*(X-a)*D2*H0a
 cand=guardcut(cand,guard)
 for i,j in combinations(range(3),2):
  u,v=mun[i],mun[j];aa,bb=ns[i],ns[j]
  bound=H0a*aa*bb*(u-v)+ma*(bb*(v-a)+aa*(a-u))
  cand=cand.gcd(bound)
  if cand.d()==0:break
 return cand.d()
