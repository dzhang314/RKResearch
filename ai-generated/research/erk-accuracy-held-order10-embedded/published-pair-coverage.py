"""Compare exact embedded pairs on one standard linear test, not general accuracy."""
from fractions import Fraction as F
from math import factorial,comb
from pathlib import Path
import importlib.util,json
import numpy as np
B=Path(__file__).parent
source=B/'two-clock-envelope-check.py'
spec=importlib.util.spec_from_file_location('exact',source)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
N=40
def stable_ray(R):
 poly=[(-1)**j*v for j,v in enumerate(R)]
 P=[]
 for sign in (-1,1):
  p=[sign*v for v in poly];p[0]+=1
  while p[0]==0:p=p[1:]
  P.append(p)
 def cert(r):
  m.hi=r
  return all(m.positive(p)[0] is not None for p in P)
 grid=np.arange(0,100001)/10000
 bad=np.flatnonzero(abs(np.polynomial.polynomial.polyval(grid,list(map(float,poly))))>1)
 n=int(bad[0]) if len(bad) else 100000
 L=0;U=100000
 if cert(F(n-1,10000)):L=n-1;U=n
 while U-L>1:
  j=(L+U)//2
  if cert(F(j,10000)):L=j
  else:U=j
 assert cert(F(L,10000))
 upper=None
 for j in sorted(set([n,n+1,U,U+1,100000])):
  if L<j<=100000 and abs(sum(v*F(j,10000)**k for k,v in enumerate(poly)))>1:
   upper=j/10000;break
 return dict(stability_lower=L/10000,stability_upper=upper)

def analyze(t):
 a=[list(map(F,r)) for r in t['A']]
 b=list(map(F,t['b']));b0=list(map(F,t['low']))
 R=m.poly(a,b);R[0]=F(1)
 D=m.poly(a,[v-w for v,w in zip(b,b0)])
 # E(u)=R(-u)-exp(-u), with a rigorous alternating-series remainder.
 E=[(-1)**j*((R[j] if j<len(R) else 0)-F(1,factorial(j))) for j in range(N+1)]
 kE=next(j for j,v in enumerate(E) if v);kD=next(j for j,v in enumerate(D) if v)
 k=min(kE,kD);sg=1 if (-1)**kD*D[kD]>0 else -1
 dp=[F(0)]*(N+2-k);ep=dp[:]
 for j in range(k,len(D)):dp[j-k]=sg*(-1)**j*D[j]
 for j in range(k,N+1):ep[j-k]=E[j]
 def inequalities():
  for sign in (-1,1):
   p=[v+sign*w for v,w in zip(dp,ep)];p[-1]-=F(1,factorial(N+1))
   # Remove exact factors u, positive on the open ray.
   while p and p[0]==0:p=p[1:]
   yield p
 P=list(inequalities())
 near=all(p[0]>0 for p in P)
 base=dict(**stable_ray(R),order=t['p'],stages=len(a),linear_estimator_grade=kD,linear_error_grade=kE,leading_estimator=float(abs(D[kD])),leading_primary=float(abs(E[kE])),sum_abs_difference=float(sum(abs(v-w) for v,w in zip(b,b0))))
 if not near:return dict(base,certified_lower=0,upper_witness=0,near_origin_failure=True)
 def cert(r):
  m.hi=r
  return all(m.positive(p)[0] is not None for p in P)
 def witness(r):
  d=sum(v*r**j for j,v in enumerate(dp))
  e=sum(v*r**j for j,v in enumerate(ep))
  return abs(d)-abs(e)+r**(N+1-k)/factorial(N+1)
 grid=np.arange(0,100001)/10000
 v=np.polynomial.polynomial.polyval(grid,list(map(float,dp)))
 w=np.polynomial.polynomial.polyval(grid,list(map(float,ep)))
 bad=np.flatnonzero(v<abs(w));n=int(bad[0]) if len(bad) else 100000
 L=0;U=100000
 if n==100000 and cert(F(10)):L=100000
 elif n>1 and cert(F(n-1,10000)):L=n-1;U=n
 while U-L>1:
  j=(L+U)//2
  if cert(F(j,10000)):L=j
  else:U=j
 assert L==0 or cert(F(L,10000))
 upper=None
 for j in sorted(set([n,n+1,n+2,n+10,U,U+1,U+2,U+10,100000])):
  if L<j<=100000 and witness(F(j,10000))<0:upper=j/10000;break
 infinite=False
 if L==100000 and upper is None:
  # On u>=10, e^-u in (0,1]; shifted coefficient positivity
  # proves signed D > |R|+1, hence dominance on the entire tail.
  q=[]
  for sign in (-1,1):
   p=[(-1)**j*(sg*d+sign*r) for j,(d,r) in enumerate(zip(D,R))]
   p[0]-=1
   q.append([sum(p[j]*comb(j,i)*10**(j-i) for j in range(i,len(p))) for i in range(len(p))])
  infinite=all(row[0]>0 and min(row)>=0 for row in q)
  if infinite:base['tail_shifted_coefficients']=[[str(v) for v in row] for row in q]
 return dict(base,certified_lower=L/10000,upper_witness=upper,near_origin_failure=False,infinite_coverage=infinite)
if __name__=='__main__':
 data=json.loads((B.parent/'erk-accuracy-embedded-adaptive'/'tableaux.json').read_text());out={}
 for name,t in data.items():
  out[name]=analyze(t);print(name,out[name],flush=True)
 (B/'published-pair-coverage.json').write_text(json.dumps(out,indent=2)+'\n')
