"""Frozen embedded adaptive controller; actual RHS evaluations include rejected steps."""
from pair import *
import argparse
def execute(P,T,rep,m,q,tol,kind):
 d=m['physicalDimension'];unit=Q(m['T'])/2**20;end=2**20
 y=tuple(map(Q,m['frozenStates'][0]));p=T.p;s=T.s
 with G.context(precision=q):
  y=tuple(map(G.mpfr,y));i=0;h=2**18;cost=rej=accepted=stagnant=zero=0;first=None;grid=[];attempts=0;maxe=0.;status='complete'
  while i<end:
   h=min(h,end-i);newcost=s-int(first is not None)
   if cost+newcost>DES['maxRHS']:status='rhs-budget';break
   step=G.mpfr(unit*h);Y,E,K1,Ks=trial(P,rep,y,step,T.fsal,kind,first);cost+=newcost;attempts+=1
   if not all(G.is_finite(x)and abs(x)<2**30 for x in Y):status='nonfinite-or-guard';break
   # Controller arithmetic deliberately separate. The RK/RHS operations,
   # including the estimator weighted sum, are q-bit; RMS/controller use
   # high precision. The step lattice is exactly representable for q>=24.
   with G.context(precision=128):e=float(norm(E,d))
   if not math.isfinite(e):status='nonfinite-estimate';break
   if e<=tol:
    maxe=max(e,maxe);zero+=int(e==0);stagnant+=int(Y==y)
    y=Y;i+=h;grid.append(h);accepted+=1;first=Ks if T.fsal else None
   else:
    rej+=1;first=K1
    if h==1:status='minimum-step-rejected';break
   factor=5. if e==0 else min(5.,max(.2,.9*(tol/e)**(1/p)))
   h1=max(1,int(round(h*factor)))
   if e>tol:h1=min(h-1,h1)
   h=h1
  out={'status':status,'RHS':cost,'accepts':accepted,'rejects':rej,'attempts':attempts,'zeroAcceptedEstimates':zero,'stagnantAcceptedState':stagnant,
       'acceptedMaxEstimateToTol':maxe/tol,'ticksCompleted':i}
  return tuple(map(Q,y)),grid,out
def replay(P,T,rep,m,grid):
 unit=Q(m['T'])/2**20
 with G.context(precision=HP):
  y=tuple(G.mpfr(Q(a))for a in m['frozenStates'][0])
  for h in grid:y=primary(P,rep,y,G.mpfr(unit*h),T.fsal)
 return y
def block(m):
 P=Program(m);d=m['physicalDimension'];i=m['index'];X=tuple(map(Q,gzread(BASE/f'reference-{i:02d}.json.gz')['adaptiveEndpoint']['endpoint']))
 R=[];start=time.monotonic()
 for n,z in TABLES.items():
  T=Pair(z);RH=T.cast(HP);cache={}
  for q0,ks in DES['precisionToleranceExponents'].items():
   q=int(q0);U=Pair(z,q);RU=U.cast(HP);A=U.cast(q)
   for k in ks:
    for name in DES['estimatorVariants']:
     Y,grid,out=execute(P,U,A,m,q,2.**-k,name)
     row={'method':n,'precision':q,'toleranceExponent':k,'estimator':name,**out}
     if out['status']=='complete':
      assert sum(grid)==2**20
      g=tuple(grid);key=(q,g)
      if g not in cache:cache[g]=replay(P,T,RH,m,grid)
      if key not in cache:cache[key]=replay(P,U,RU,m,grid)
      V,W=cache[g],cache[key]
      with G.context(precision=576):
       xx=tuple(map(G.mpfr,X));yy=tuple(map(G.mpfr,Y))
       # The grid is held fixed when splitting error channels; it is not
       # the grid that an ideal controller necessarily would have chosen.
       a=sub(V,xx);b=sub(W,V);c=sub(yy,W);tot=sub(yy,xx)
       row['errorLog2RMS']={'truncation':lognorm(a,d),'storage':lognorm(b,d),'arithmetic':lognorm(c,d),'total':lognorm(tot,d)}
      row['meshSHA256']=hashlib.sha256(','.join(map(str,grid)).encode()).hexdigest()
      row['minH']=min(grid);row['maxH']=max(grid)
     R.append(row)
  print(m['id'],n,'complete',sum(v['status']=='complete'for v in R if v['method']==n),'sec',round(time.monotonic()-start,1),flush=True)
 out0={'id':m['id'],'rows':R}
 gzwrite(BASE/f'adapt-{i:02d}.json.gz',out0)
 print('DONE',m['id'],len(R),'completed',sum(v['status']=='complete'for v in R),'RHS',sum(v['RHS']for v in R),'sec',round(time.monotonic()-start,1),flush=True)
def main():
 a=argparse.ArgumentParser();a.add_argument('--models',nargs='+',type=int);q=a.parse_args()
 for m in MODELS:
  if q.models is not None and m['index']not in q.models:continue
  if not (BASE/f'adapt-{m["index"]:02d}.json.gz').exists():block(m)
if __name__=='__main__':main()
