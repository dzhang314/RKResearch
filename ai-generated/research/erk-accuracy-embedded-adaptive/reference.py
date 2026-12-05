"""Independent polynomial-Taylor references with exact residual tubes."""
from truth_base import *
import time
def path(P,y,T,N=64,segments=1,bits=448):
 y=tuple(map(Q,y));h=Q(T)/segments;R=Q(0);steps=[]
 for k in range(segments):
  X=series(P,y,h,N,bits);end,rad,eps,ex=certify(P,y,h,X);R=rad+R*2**ex
  if R>=Q(1,64):raise ArithmeticError('propagated certificate escaped tube')
  steps.append((rad,ex));y=tuple(end)
 return y,R,steps
def alternate(P,y,T,N,segments):
 h=Q(T)/segments
 for _ in range(segments):
  X=series(P,y,h,N,512)
  with G.context(precision=512):y=tuple(sum(a,G.mpfr(0))for a in X)
 return tuple(map(Q,y))
def reference(P,y,T,minseg=1):
 attempts=[(max(minseg,j),n)for j,n in ((1,80),(2,80),(4,80),(8,80),(16,80),(32,80),(64,80))]
 for s,n in attempts:
  try:
   out,r,steps=path(P,y,T,n,s)
   if r<=Q(1,10**65):break
  except (AssertionError,ArithmeticError,ValueError):continue
 else:raise ValueError('Unable to certify selected endpoint')
 u=alternate(P,list(map(Q,y)),T,n+16,2*s)
 dif=max(abs(x-z)for x,z in zip(out,u))
 assert dif<max(Q(1,10**70),r*2),(float(dif),float(r))
 with G.context(precision=128,round=G.RoundUp):upper=str(Q(G.mpfr(r)))
 return {'endpoint':list(map(str,out)),'certifiedRadiusUpper':upper,'radiusFloat':float(r),'alternateDifference':float(dif),
         'segments':s,'degree':n,'growthExponents':[e for _,e in steps]}
def main():
 p=argparse.ArgumentParser();p.add_argument('--models',nargs='+',type=int);a=p.parse_args()
 for m in MODELS:
  if a.models is not None and m['index']not in a.models:continue
  name=BASE/f'reference-{m["index"]:02d}.json.gz'
  if name.exists():continue
  start=time.monotonic();P=Poly(Program(m));R=[]
  for j,h in enumerate(map(Q,m['localHs'])):
   for i,x in enumerate(m['frozenStates']):
    R.append(dict(step=j,state=i,**reference(P,x,h)))
  E=reference(P,m['frozenStates'][0],Q(m['T']),8)
  z=dict(id=m['id'],local=R,adaptiveEndpoint=E);gzwrite(name,z)
  print(m['id'],'radius',max(v['radiusFloat']for v in R+[E]),'segments',[v['segments']for v in R+[E]],'sec',round(time.monotonic()-start,1),flush=True)
if __name__=='__main__':main()
