from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'erk12-nineteen-protected-four-four-nonneutral-stationary-binary-exclusion'))
from ring import *
def det(f):
 if len(f)==1:return f[0][0]
 return sum(((-1)**i*v*det([r[:i]+r[i+1:] for r in f[1:]]) for i,v in enumerate(f[0])),E(0))
from itertools import combinations
def check(ie,ia):
 mus=[z for i,z in enumerate(roots) if i not in (ie,ia)];aa=roots[ia];t0=aa/2;p0=P0(monic(mus))
 harmonic=p0-p0(t0)*(T/t0)**2*(2-T/t0);Q,r=harmonic.div(T-t0);assert not r and Q.degree()==2;X=configure(Q)
 a=E(aa);t=E(t0);z=E(T);mu=list(map(E,mus));e=E(roots[ie]);pm=P(monic(mus));d2=(X-t)*(X-z);L=(pm-pm(t)*(X/t)**2*(2-X/t)).idiv(d2)
 pts=mu+[a];N=[d2*(X-a)*X**i for i in range(3)];F=[Ji(n-pm*n(E(0))*(1-X/a)/pm(E(0))) for n in N]
 z0=X**2*(X-a)**2;B=Ji(Ji(z0));pH=Ji(pm*X*(X-a));rows=[[f(y) for y in pts] for f in [*F,B]];extra=[pH(y) for y in pts]
 etas=[X**i+N[i](E(0))*L/(pm(E(0))*a) for i in range(3)]
 den=X*L;h=den*det(rows)
 for i,eta in enumerate(etas):
  rep=rows.copy();rep[i]=extra;h-=eta*det(rep)
 assert h.d()==2;h=h.idiv(X);assert h.d()==1;h=h/h.c[-1];h.c[0].inv()
 def cut(q):return P(q).div(h)[1]
 R=[[cut(den*v-etas[i]*w) for v,w in zip(row,extra)] for i,row in enumerate(rows[:3])]+[[P(v) for v in rows[3]]]
 def de(mt):
  if len(mt)==1:return mt[0][0]
  return cut(sum(((-1)**i*v*de([r[:i]+r[i+1:] for r in mt[1:]]) for i,v in enumerate(mt[0])),P()))
 def interp_Q(vs):
  r=[P(),P(),P()]
  for i,x in enumerate(mu):
   y,z=[w for j,w in enumerate(mu) if j!=i];d=(x-y)*(x-z)
   for k,v in enumerate([y*z,-y-z,E(1)]):r[k]+=cut(vs[i]*v/d)
  return list(map(cut,r))
 def unit(x):
  c=cut(x);assert c.d()==0;c.c[0].inv()
 gates=[]
 for ids in combinations(range(4),3):
  gs=[(-1)**j*de([[w for i,w in enumerate(R[r]) if i!=j] for r in ids]) for j in range(4)]
  g=[];A=[]
  for i,x in enumerate(mu):
   co=E(1)
   for j,u in enumerate(pts):
    if i!=j:co*=x-u
   g.append(cut(co*gs[i]));A.append(cut(g[-1]*d2(x)))
  rr=interp_Q([cut(A[(i+1)%3]*A[(i+2)%3]) for i in range(3)])
  ks=[interp_Q([cut(c*t) for c,t in zip(row[:3],g)]) for row in R]
  aa,bb,cc=ks[3];dd,ee,ff=[cut(rr[2]*ks[2][i]+rr[1]*ks[1][i]+rr[0]*ks[0][i]) for i in range(3)]
  gates.append(cut((cc*dd-aa*ff)**2-(cc*ee-bb*ff)*(bb*dd-aa*ee)))
 unit(sum((2**i*k for i,k in enumerate(gates)),P()))
 unit(B(e))
 print(ie,ia,'distinct: honest and mixed canonical resultant units on both harmonic sheets after cutting the forbidden spare at zero',flush=True)
