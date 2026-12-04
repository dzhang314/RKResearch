import os,sys,itertools
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'erk12-nineteen-protected-four-four-nonneutral-stationary-binary-exclusion'))
from ring import *
def det(f):
 if len(f)==1:return f[0][0]
 return sum(((-1)**i*v*det([r[:i]+r[i+1:] for r in f[1:]]) for i,v in enumerate(f[0])),E(0))
def do(ie,ia):
 mu=[z for i,z in enumerate(roots) if i not in (ie,ia)];aa=roots[ia];t0=aa/2;p0=P0(monic(mu))
 harm=p0-p0(t0)*(T/t0)**2*(2-T/t0);Q,r=harm.div(T-t0);assert not r and Q.degree()==2;X=configure(Q);a=E(aa);t=E(t0);z=E(T);pm=P(monic(mu));d2=(X-t)*(X-z);q=pm-pm(t)*(X/t)**2*(2-X/t);L=q.idiv(d2)
 pts=[*map(E,mu),a];N=[d2*(X-a)*X**i for i in range(3)]
 F=[Ji(n-pm*n(E(0))*(1-X/a)/pm(E(0))) for n in N];D=X**2*(X-a)**2;B=Ji(Ji(D));hh=Ji(pm*X*(X-a))
 rows=[[f(y) for y in pts] for f in [*F,B]];origin=det(rows)
 rr=X*L*origin
 for i in range(3):
  rep=rows.copy();rep[i]=[hh(y) for y in pts];rr-=(X**i+N[i](E(0))*L/(pm(E(0))*a))*det(rep)
 assert rr.d()==2
 rr.c[-1].inv()
 print(ie,ia,'distinct-spare determinant degree',rr.d(),'on both harmonic sheets',flush=True)
