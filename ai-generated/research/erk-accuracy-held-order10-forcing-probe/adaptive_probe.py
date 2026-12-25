"""Adaptive forcing-only probes; see README for the distinct rational fixture."""
from fractions import Fraction as F
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import json,sys,mpmath as mp
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk-accuracy-held-order10-embedded'))
import adaptive as old
A=[r.copy() for r in old.A]; b=old.b; idx=old.idx; d=old.d
A[3][0]+=sum(A[1])-sum(A[3])
A[15][0]+=1-sum(A[15])
c=list(map(sum,A)); ix=sorted(set(c)); assert len(ix)==11
err=F(1,11)-sum(w*t**10 for w,t in zip(b,c))
def weights(nodes):
 out=[]
 for i,t in enumerate(nodes):
  z=F(1)
  for j,u in enumerate(nodes):
   if i!=j:z*=t-u
  out.append(err/z)
 assert all(sum(w*t**k for w,t in zip(out,nodes))==0 for k in range(10))
 assert sum(w*t**10 for w,t in zip(out,nodes))==err
 return out
q0=ix; q1=sorted([t for t in ix if t!=c[12]]+[F(18,1000)])
assert len(q1)==11
w0,w1=weights(q0),weights(q1)
assert F(22532,100)<sum(map(abs,w0))<F(22533,100)
assert F(5455,1000)<sum(map(abs,w1))<F(5456,1000)
def forcing(key):
 if key.startswith('forced_') or key=='quadrature_t10':return lambda t:t**10
 if key=='quadrature_exp':return mp.exp
 if key=='affine':return lambda t:mp.mpf(1)
 return None
def trial(args):
 key,expo,mode,prec=args
 with mp.workdps(prec):
  a=[[old.m(q) for q in r] for r in A];bb=list(map(old.m,b));cc=list(map(old.m,c));dd=list(map(old.m,d))
  y0,f,flow=old.model(key);g=forcing(key);dim=len(y0);y=y0;t=mp.mpf(0);h=mp.mpf(1)/8;tol=mp.mpf(10)**(-expo)
  calls=extra=accepted=rejected=false_accept=0;cached=None;worst=mp.mpf(0)
  def rhs(t,y):
   nonlocal calls
   calls+=1
   # Expose the same forcing value already computed by the full RHS.
   if g is None:return f(t,y),None
   v=g(t)
   if key.startswith('quadrature'):return (v,),v
   if key.startswith('forced_'):return (mp.mpf(key.split('_')[1])*y[0]+v,),v
   if key=='affine':return (v+t*y[0],),v
   raise AssertionError(key)
  def step(t,y,h,k0):
   r=k0 or rhs(t,y);K=[r[0]];G=[r[1]]
   for i in range(1,16):
    Y=tuple(y[j]+h*mp.fsum(a[i][l]*K[l][j] for l in range(i)) for j in range(dim))
    R,V=rhs(t+h*cc[i],Y);K.append(R);G.append(V)
   return tuple(y[j]+h*mp.fsum(bb[i]*K[i][j] for i in range(16)) for j in range(dim)),K,G
  def fac(e,p):
   return mp.mpf(5) if e==0 else min(mp.mpf(5),max(mp.mpf('.2'),mp.mpf('.9')*e**(-mp.mpf(1)/p)))
  while t<1:
   if accepted+rejected>=(4000 if prec<=12 else 20000) or t+h==t: return dict(case=key,mode=mode,prec=prec,tol_exp=expo,failed=True,calls=calls,extra=extra)
   h=min(h,1-t)
   if cached is None:cached=rhs(t,y)
   coarse,K,G=step(t,y,h,cached)
   scale=tuple(tol*(1+max(abs(v),abs(w))) for v,w in zip(y,coarse))
   if mode=='doubling':
    half,_,_=step(t,y,h/2,cached);fine,_,_=step(t+h/2,half,h/2,None)
    e=old.norm(tuple((a-b)/(1-mp.mpf(2)**(-10)) for a,b in zip(fine,coarse)),scale);factor=fac(e,11)
   else:
    est=tuple(h*mp.fsum(dd[i]*(K[j][k]-K[idx[-1]][k]) for i,j in enumerate(idx)) for k in range(dim))
    e=old.norm(est,scale);factor=fac(e,9)
    if mode in ('zero_probe','one_probe') and g is not None:
     nodes,weights_=(q0,w0) if mode=='zero_probe' else (q1,w1)
     values={c[i]:G[i] for i in range(16)}
     if mode=='one_probe':values[F(18,1000)]=g(t+h*old.m(F(18,1000)));extra+=1
     probe=abs(h*mp.fsum(old.m(w)*(values[node]-G[0]) for node,w in zip(nodes,weights_)))/scale[0]
     factor=min(factor,fac(probe,11));e=max(e,probe)
   with mp.workdps(90):
    truth=flow(t,y,h);actual=old.norm(tuple(v-w for v,w in zip(coarse,truth)),scale)
   ok=mp.isfinite(e) and e<=1
   if ok:
    accepted+=1;false_accept+=int(actual>1);worst=max(worst,actual);t+=h;y=coarse;cached=None
   else:rejected+=1
   h*=factor if ok else min(factor,mp.mpf('.9'))
  with mp.workdps(90):
   truth=flow(0,y0,mp.mpf(1));error=old.norm(tuple(v-w for v,w in zip(y,truth)),tuple(1+abs(v) for v in truth))
  return dict(case=key,mode=mode,prec=prec,tol_exp=expo,calls=calls,extra=extra,accepted=accepted,rejected=rejected,false_accept=false_accept,worst_accepted_ratio=float(worst),error=float(error),failed=False)
if __name__=='__main__':
 cases=old.cases+old.mixed;modes=('shared','zero_probe','one_probe','doubling')
 args=[(k,e,m,p) for p,es in [(16,(6,10,12)),(30,(6,10,14,18,22)),(55,(6,10,14,18,22,26))] for k in cases for e in es for m in modes]
 if '--pilot' in sys.argv: args=[(k,e,m,p) for k in ['quadrature_t10','quadrature_exp','forced_1e-6','forced_0.1','exponential'] for p,e in [(16,10),(30,18),(55,26)] for m in modes]
 if '--low' in sys.argv:args=[(k,e,m,p) for p,es in [(8,(4,6,7)),(12,(8,10,11))] for k in ['quadrature_t10','quadrature_exp','forced_1e-6','forced_0.1','exponential'] for e in es for m in modes]
 with ProcessPoolExecutor(max_workers=6) as pool:
  with open(Path(__file__).with_name('low.jsonl' if '--low' in sys.argv else 'pilot.jsonl' if '--pilot' in sys.argv else 'observations.jsonl'),'w') as f:
   for a in pool.map(trial,args):f.write(json.dumps(a)+'\n');f.flush()
