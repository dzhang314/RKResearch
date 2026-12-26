"""Held ODE adaptive comparison for numerical Zhang10 companions."""
from pathlib import Path
from fractions import Fraction as F
from concurrent.futures import ProcessPoolExecutor
import json,sys,mpmath as mp
import adaptive as old
B=Path(__file__).parent
x=list(map(F,(B/'Zhang10.txt').read_text().split()));A=[x[i*(i-1)//2:i*(i+1)//2] for i in range(16)];b=x[120:]
companions=json.loads((B/'two-clock-high-precision.json').read_text())['checks']
small=json.loads((B/'two-clock-small-taps.json').read_text())['checks'] if (B/'two-clock-small-taps.json').exists() else []
calibrated=json.loads((B/'two-clock-chain-calibrated.json').read_text())['checks'] if (B/'two-clock-chain-calibrated.json').exists() else []
def trial(args):
 key,expo,mode,prec=args
 with mp.workdps(prec):
  fixture=None if mode=='doubling' else (calibrated if mode.startswith('cal') else small if mode.startswith('small') else companions)[int(mode[-1])]
  rows=A if fixture is None else A+[list(map(F,r)) for r in fixture['new_rows']]
  a=[[old.m(v) for v in r] for r in rows];bs=list(map(old.m,b));cc=[old.m(sum(r)) for r in rows]
  d=[] if fixture is None else list(map(old.m,map(F,fixture['difference'])))
  y0,f,flow=old.model(key);y=y0;dim=len(y);t=mp.mpf(0);h=mp.mpf(1)/8;tol=mp.mpf(10)**(-expo)
  calls=accepted=rejected=false_accept=0;cached=None;worst=mp.mpf(0)
  def rhs(t,y):
   nonlocal calls;calls+=1;return f(t,y)
  def step(t,y,h,n,k0=None):
   K=[rhs(t,y) if k0 is None else k0]
   for i in range(1,n):
    Y=tuple(y[j]+h*mp.fsum(a[i][l]*K[l][j] for l in range(i)) for j in range(dim));K.append(rhs(t+h*cc[i],Y))
   return tuple(y[j]+h*mp.fsum(bs[i]*K[i][j] for i in range(16)) for j in range(dim)),K
  while t<1:
   h=min(h,1-t)
   if accepted+rejected>=1200 or t+h==t:return dict(case=key,mode=mode,prec=prec,tol_exp=expo,failed=True,calls=calls,accepted=accepted,rejected=rejected,false_accept=false_accept)
   if cached is None:cached=rhs(t,y)
   coarse,K=step(t,y,h,16 if mode=='doubling' else 18,cached)
   if mode=='doubling':
    half,_=step(t,y,h/2,16,cached);fine,_=step(t+h/2,half,h/2,16);est=tuple((v-w)/(1-mp.mpf(2)**(-10)) for v,w in zip(fine,coarse));exponent=mp.mpf(1)/11
   else:
    # Center at the first sample to enforce the intended zero-sum difference.
    est=tuple(h*mp.fsum(d[i]*(K[i][j]-K[0][j]) for i in range(1,18)) for j in range(dim));exponent=mp.mpf(1)/10
   scale=tuple(tol*(1+max(abs(v),abs(w))) for v,w in zip(y,coarse));e=old.norm(est,scale)
   with mp.workdps(90):
    truth=flow(t,y,h);actual=old.norm(tuple(v-w for v,w in zip(coarse,truth)),scale)
   ok=mp.isfinite(e) and e<=1
   if ok:accepted+=1;false_accept+=int(actual>1);worst=max(worst,actual);t+=h;y=coarse;cached=None
   else:rejected+=1
   factor=mp.mpf(5) if e==0 else min(mp.mpf(5),max(mp.mpf('.2'),mp.mpf('.9')*e**(-exponent)))
   h*=factor if ok else min(factor,mp.mpf('.9'))
  with mp.workdps(90):
   truth=flow(0,y0,mp.mpf(1));error=old.norm(tuple(v-w for v,w in zip(y,truth)),tuple(1+abs(v) for v in truth))
  return dict(case=key,mode=mode,prec=prec,tol_exp=expo,calls=calls,accepted=accepted,rejected=rejected,false_accept=false_accept,worst_accepted_ratio=float(worst),error=float(error),failed=False)

if __name__=='__main__':
 cases=old.cases+old.mixed
 modes=('companion0','companion1','companion2','doubling')
 grid=[(12,6),(12,10),(16,10),(16,12),(30,14),(30,18),(55,18),(55,26)]
 if '--pilot' in sys.argv:cases=['quadrature_t10','quadrature_exp','forced_1e-6','forced_0.1','logistic','oscillator'];grid=[(12,6),(16,10),(30,18),(55,26)]
 if '--low' in sys.argv:cases=['quadrature_t10','quadrature_exp','forced_1e-6','forced_0.1','logistic','oscillator','decay32'];grid=[(8,4),(8,6),(8,7),(12,11)]
 if '--small' in sys.argv:modes=tuple('small'+str(i) for i in range(len(small)))
 if '--calibrate-chain' in sys.argv:modes=tuple('cal'+str(i) for i in range(len(calibrated)))
 args=[(k,e,m,p) for p,e in grid for k in cases for m in modes]
 out=B/('two-clock-adaptive-calibrated.jsonl' if '--calibrate-chain' in sys.argv else 'two-clock-adaptive-small.jsonl' if '--small' in sys.argv else 'two-clock-adaptive-low.jsonl' if '--low' in sys.argv else 'two-clock-adaptive-pilot.jsonl' if '--pilot' in sys.argv else 'two-clock-adaptive.jsonl')
 with ProcessPoolExecutor(max_workers=6) as pool,open(out,'w') as f:
  for r in pool.map(trial,args):f.write(json.dumps(r)+'\n');f.flush()
