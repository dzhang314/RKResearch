"""Actual adaptive controls for the synchronized Zhang10 estimator fixture."""
from fractions import Fraction
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import json,sys,mpmath as mp
B=Path(__file__).resolve().parent
x=[Fraction(s) for s in (B/'Zhang10.txt').read_text().split()]
assert len(x)==136
A=[];off=0
for i in range(16):A.append(x[off:off+i]);off+=i
b=x[120:];sync=sum(A[2])-sum(A[14]);assert sync==Fraction(-2,10**77)
A[14][0]+=sync
idx=[2,9,10,13,14];assert len({sum(A[i]) for i in idx})==1
d=[Fraction(z,10**18) for z in [-999722261312325018,3280604518472961,6710317840371263,-10268661046519206,1000000000000000000]]
assert sum(d)==0
def m(q):return mp.mpf(q.numerator)/q.denominator
cases=['quadrature_t10','quadrature_exp','exponential','logistic','affine','oscillator','decay32']
tol_exp=(6,10,14,18,22,26)
mixed=['forced_1e-6','forced_1e-3','forced_0.1','forced_1']
def model(key):
 if key=='quadrature_t10':return (mp.mpf(0),),lambda t,y:(t**10,),lambda t,y,h:(y[0]+((t+h)**11-t**11)/11,)
 if key=='quadrature_exp':return (mp.mpf(0),),lambda t,y:(mp.exp(t),),lambda t,y,h:(y[0]+mp.exp(t)*mp.expm1(h),)
 if key=='exponential':return (mp.mpf(1),),lambda t,y:y,lambda t,y,h:(y[0]*mp.exp(h),)
 if key=='logistic':return (mp.mpf('0.5'),),lambda t,y:(y[0]*(1-y[0]),),lambda t,y,h:(y[0]/(y[0]+(1-y[0])*mp.exp(-h)),)
 if key=='affine':
  def p(t):return mp.sqrt(mp.pi/2)*mp.erf(t/mp.sqrt(2))
  return (mp.mpf(0),),lambda t,y:(1+t*y[0],),lambda t,y,h:(mp.exp((t+h)**2/2)*(mp.exp(-t*t/2)*y[0]+p(t+h)-p(t)),)
 if key=='oscillator':
  return (mp.mpf(1),mp.mpf(0)),lambda t,y:(-y[1],y[0]),lambda t,y,h:(mp.cos(h)*y[0]-mp.sin(h)*y[1],mp.sin(h)*y[0]+mp.cos(h)*y[1])
 if key=='decay32':return (mp.mpf(1),),lambda t,y:(-32*y[0],),lambda t,y,h:(y[0]*mp.exp(-32*h),)
 if key.startswith('forced_'):
  lam=mp.mpf(key.split('_')[1])
  def exact(t,y,h):
   out=mp.exp(lam*h)*y[0]
   for k in range(11):
    term=h**(k+1)/(k+1);acc=term;n=0
    while term:
     n+=1;term*=lam*h/(n+k+1)
     acc+=term
     if abs(term)<mp.eps*abs(acc):break
    out+=mp.binomial(10,k)*t**(10-k)*acc
   return (out,)
  return (mp.mpf(0),),lambda t,y:(lam*y[0]+t**10,),exact
 raise KeyError(key)
def norm(delta,scale):return mp.sqrt(mp.fsum((v/s)**2 for v,s in zip(delta,scale))/len(delta))
def trial(args):
 key,expo,mode,prec=args
 with mp.workdps(prec):
  a=[[m(q) for q in r] for r in A]; bb=[m(q) for q in b];cc=[m(sum(r)) for r in A];dd=[m(q) for q in d]
  y0,f,flow=model(key);dim=len(y0);y=y0;t=mp.mpf(0);h=mp.mpf(1)/8;tol=mp.mpf(10)**(-expo)
  calls=accepted=rejected=false_accept=0;cached=None;worst=mp.mpf(0);last=None;trace=[]
  def rhs(t,y):
   nonlocal calls;calls+=1;return f(t,y)
  def step(t,y,h,k0=None):
   K=[rhs(t,y) if k0 is None else k0]
   for i in range(1,16):
    Y=tuple(y[j]+h*mp.fsum(a[i][l]*K[l][j] for l in range(i)) for j in range(dim))
    K.append(rhs(t+h*cc[i],Y))
   Y=tuple(y[j]+h*mp.fsum(bb[i]*K[i][j] for i in range(16)) for j in range(dim))
   return Y,K
  while t<1:
   if accepted+rejected>=20000:raise RuntimeError((key,expo,mode,'attempt cap'))
   h=min(h,1-t)
   if cached is None:cached=rhs(t,y)
   coarse,K=step(t,y,h,cached)
   if mode=='shared':
    # Exact zero-sum evaluation, cancellation-free on equal-clock RHS.
    est=tuple(h*mp.fsum(dd[i]*(K[j][k]-K[idx[-1]][k]) for i,j in enumerate(idx)) for k in range(dim))
    exponent=mp.mpf(1)/9
   else:
    half,_=step(t,y,h/2,cached)
    fine,_=step(t+h/2,half,h/2)
    est=tuple((a-b)/(1-mp.mpf(2)**(-10)) for a,b in zip(fine,coarse))
    exponent=mp.mpf(1)/11
   scale=tuple(tol*(1+max(abs(v),abs(w))) for v,w in zip(y,coarse))
   er=norm(est,scale)
   if not mp.isfinite(er):er=mp.inf
   truth=flow(t,y,h);actual=norm(tuple(v-w for v,w in zip(coarse,truth)),scale)
   ok=er<=1
   if ok:
    accepted+=1;false_accept+=int(actual>1);worst=max(worst,actual)
    t+=h;y=coarse;cached=None;last=actual
   else:rejected+=1
   if len(trace)<16:trace.append([float(t),float(h),float(er),float(actual),ok])
   factor=mp.mpf(5) if er==0 else min(mp.mpf(5),max(mp.mpf('.2'),mp.mpf('.9')*er**(-exponent)))
   h*=factor if ok else min(factor,mp.mpf('.9'))
  truth=flow(mp.mpf(0),y0,mp.mpf(1))
  error=norm(tuple(v-w for v,w in zip(y,truth)),tuple(1+abs(v) for v in truth))
  return dict(case=key,mode=mode,prec=prec,tol_exp=expo,calls=calls,accepted=accepted,rejected=rejected,false_accept=false_accept,worst_accepted_ratio=float(worst),error=float(error),trace=trace)
if __name__=='__main__':
 extra='--extra' in sys.argv
 args=([(k,e,m,80) for k in cases for e in range(6,27) if e not in tol_exp for m in ('shared','doubling')]+[(k,e,m,p) for k in mixed for e in tol_exp for m in ('shared','doubling') for p in (55,80)]) if extra else [(k,e,m,p) for p in (55,80) for k in cases for e in tol_exp for m in ('shared','doubling')]
 with ProcessPoolExecutor(max_workers=6) as pool:
  with open(B/('extra.jsonl' if extra else 'observations.jsonl'),'w') as f:
   for r in pool.map(trial,args):
    f.write(json.dumps(r)+'\n');f.flush()
