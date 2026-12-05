"""High-precision true lower/high defects, actual estimator formation."""
from pair import *
import argparse
KINDS=['direct','centered','separateIncrement','separateState']
def val(P,pair,stored,prec,y,h):
 with G.context(precision=prec):
  rep=pair.cast(prec);y=tuple(map(G.mpfr,y));h=G.mpfr(h);return local(P,rep,y,h,pair.fsal)
def block(m):
 P=Program(m);d=m['physicalDimension'];i=m['index'];R=gzread(BASE/f'reference-{i:02d}.json.gz')['local'];out=[];HPdis=0.;refrel=0.
 start=time.monotonic();cnt=0;checks=0;zero=0
 for n,z in TABLES.items():
  T=Pair(z);S={q:Pair(z,q)for q in DES['localPrecisions']}
  for r in R:
   y=list(map(Q,m['frozenStates'][r['state']]));h=Q(m['localHs'][r['step']]);X=list(map(Q,r['endpoint']))
   A=val(P,T,False,HP,y,h)
   with G.context(precision=576):
    I=tuple(G.mpfr(x-y0)for x,y0 in zip(X,y));errh=sub(A['high'],I);errl=sub(A['low'],I);D=sub(A['high'],A['low'])
    rad=G.mpfr(Q(r['certifiedRadiusUpper']))
    refrel=max(refrel,float(rad/norm(errh,d)),float(rad/norm(errl,d)))
    # All high precision direct representations agree up to precision.
    for k in KINDS:
     e=norm(sub(A[k],D),d);assert e< G.exp2(-300)*max(G.mpfr(1),norm(D,d)),(m['id'],n,k,e)
    row={'method':n,'step':r['step'],'state':r['state'],'idealHigh':lognorm(errh,d),'idealLow':lognorm(errl,d),
         'idealEstimate':lognorm(D,d),'idealEstimatorToLow':logratio(D,errl,d),
         'idealEstimatorToHigh':logratio(D,errh,d),'format':{}}
    if r['state']==0 and r['step']in (0,3):
     B=val(P,T,False,576,y,h)
     for k in A:
      HPdis=max(HPdis,float(norm(sub(A[k],B[k]),d)/max(norm(B[k],d),G.exp2(-600))))
     checks+=1
   for q,U in S.items():
    B=val(P,U,True,HP,y,h);C=val(P,U,True,q,y,h);cnt+=1
    with G.context(precision=576):
     v={'primaryStorage':lognorm(sub(B['high'],A['high']),d),'primaryArithmetic':lognorm(sub(C['high'],B['high']),d),
        'primaryTotal':lognorm(sub(C['high'],I),d),'estimators':{}}
     for k in KINDS:
      v['estimators'][k]={'actual':lognorm(C[k],d),'coefficientError':lognorm(sub(B[k],A[k]),d),
         'arithmeticError':lognorm(sub(C[k],B[k]),d),'totalVsIdeal':lognorm(sub(C[k],D),d),
         'toLowDefect':logratio(C[k],errl,d),'relativeVectorError':logratio(sub(C[k],D),D,d),
         'toHighDefect':logratio(C[k],errh,d),'zero':not bool(sq(C[k],d))}
      zero+=v['estimators'][k]['zero']
     row['format'][str(q)]=v
   out.append(row)
 assert refrel<1e-6 and HPdis<2**-260,(m['id'],refrel,HPdis)
 out0={'id':m['id'],'rows':out,'report':{'maps':cnt,'HPReplays':checks,'maxHPRelativeReplay':HPdis,'maxReferenceRadiusOverDefect':refrel,'zeroEstimates':zero}}
 gzwrite(BASE/f'local-{i:02d}.json.gz',out0)
 print(m['id'],out0['report'],'sec',round(time.monotonic()-start,2),flush=True)
def main():
 a=argparse.ArgumentParser();a.add_argument('--models',nargs='+',type=int);q=a.parse_args()
 for m in MODELS:
  if q.models is not None and m['index']not in q.models:continue
  if not (BASE/f'local-{m["index"]:02d}.json.gz').exists():block(m)
if __name__=='__main__':main()
