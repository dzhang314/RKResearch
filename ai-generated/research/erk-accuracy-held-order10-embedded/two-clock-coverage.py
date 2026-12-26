"""Certified estimator coverage brackets on the negative axis for stored companions."""
import importlib.util,json
from pathlib import Path
from fractions import Fraction as F
from math import factorial
import numpy as np
B=Path(__file__).parent
spec=importlib.util.spec_from_file_location('envelope_check',B/'two-clock-envelope-check.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
def load(name):return json.loads((B/name).read_text())['checks']
def covered(f,r):
 m.hi=r
 return all(x['positive'] for x in m.check(f)['checks'])
def analyze(f):
 # The executed estimator is centered on K[0]; use its exact coefficient vector.
 f=dict(f);d=list(map(F,f['difference']));d[0]=-sum(d[1:])
 f['difference']=[str(v) for v in d]
 D=m.poly(m.A+[list(map(F,r)) for r in f['new_rows']],d)
 sg=1 if D[10]>0 else -1
 assert D[10]!=0
 # Numerical localization only; both reported bounds are subsequently exact.
 v=np.arange(0,47001)/10000
 dp=np.polynomial.polynomial.polyval(v,[float(sg*(-1)**j*D[j]) for j in range(10,len(D))])
 ep=np.polynomial.polynomial.polyval(v,[float((-1)**j*((m.R[j] if j<len(m.R) else 0)-F(1,factorial(j)))) for j in range(10,41)])
 bad=np.flatnonzero(dp<abs(ep))
 n=int(bad[0]) if len(bad) else 47000
 # The entire interval [1e-6, L] is certified, checking signs independently.
 L=0;U=47000
 if n==47000 and covered(f,F(47,10)):L=47000
 elif n>1 and covered(f,F(n-1,10000)):L=n-1;U=n
 # Numerical first negative is not necessarily the first mathematically;
 # use binary search with certified positivity instead.
 while U-L>1:
  k=(L+U)//2
  if covered(f,F(k,10000)):L=k
  else:U=k
 assert L>0
 assert covered(f,F(L,10000))
 # A failure of positivity certification alone is not a true upper bound.
 # Search for rational point witnesses and report only when verified.
 witness=None
 lo=max(L+1,n)
 for k in sorted(set([lo,lo+1,lo+2,lo+5,lo+10,lo+20,n,n+1,n+2,n+5,n+10,n+20,47000])):
  if k<=L or k>47000:continue
  gap=m.counterexample(f,F(k,10000))
  if gap<0:witness=dict(u=k/10000,normalized_upper_gap=float(gap));break
 return dict(clocks=f['clocks'],gain=float(f['gain']),max_tap=float(f['max_tap']),certified_lower=L/10000,witness=witness,first_sampled_failure=n/10000 if len(bad) else None)
if __name__=='__main__':
 out={}
 for name,fn in [('original','two-clock-high-precision.json'),('small','two-clock-small-taps.json'),('calibrated','two-clock-chain-calibrated.json')]:
  out[name]=[]
  for f in load(fn):
   x=analyze(f);out[name].append(x);print(name,x,flush=True)
   (B/'two-clock-coverage.json').write_text(json.dumps(out,indent=2)+'\n')
 (B/'two-clock-coverage.json').write_text(json.dumps(out,indent=2)+'\n')
