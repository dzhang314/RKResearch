"""Actual rounded probe evaluation on fixed pure forcing samples."""
import mpmath as mp,json
from adaptive_probe import q0,q1,w0,w1,old
from pathlib import Path
def run():
 for dps in (8,12,16,30,55):
  for k in range(0,13):
   for t0 in ('0','0.5','1','2'):
    for name,nodes,weights in [('zero',q0,w0),('one',q1,w1)]:
     with mp.workdps(110):
      t=mp.mpf(t0);h=mp.mpf(2)**(-k);v0=mp.exp(t)
      exact=h*mp.fsum(old.m(w)*(mp.exp(t+h*old.m(x))-v0) for x,w in zip(nodes,weights))
     with mp.workdps(dps):
      t=mp.mpf(t0);h=mp.mpf(2)**(-k);v=mp.exp(t)
      approx=h*mp.fsum(old.m(w)*(mp.exp(t+h*old.m(x))-v) for x,w in zip(nodes,weights))
     with mp.workdps(110):
      yield dict(dps=dps,k=k,t=t0,mode=name,exact=float(exact),approx=float(approx),relative_arithmetic_error=float(abs(approx-exact)/abs(exact)))
if __name__=='__main__':
 with Path(__file__).with_name('roundoff.jsonl').open('w') as f:
  for r in run():f.write(json.dumps(r)+'\n')
