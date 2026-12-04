from pathlib import Path
import sys,os
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'erk12-nineteen-protected-four-four-nonneutral-stationary-binary-exclusion'))
from ring import *
def check(ie,ia):
 X=configure(T-1);a=E(roots[ia]);mu=[E(r) for k,r in enumerate(roots) if k not in (ie,ia)]
 D=X**2*(X-a)**2;t=Ji(D);b=Ji(t);ms=[r**2*(r-a) for r in mu]
 ht=interp([(r,t(r)/m) for r,m in zip(mu,ms)])
 hb=interp([(r,b(r)/m) for r,m in zip(mu,ms)]+[(a,ht(a)*b(a)/t(a))])
 assert (ht.d(),hb.d(),ht.gcd(hb).d())==(2,3,0)
 print(ie,ia,'canonical full harmonic cubic: fixed quadratic/cubic gcd 1',flush=True)
