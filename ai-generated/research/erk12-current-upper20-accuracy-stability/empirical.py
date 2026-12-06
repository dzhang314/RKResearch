"""Benchmark the current minimum-known exact ERK12 witness without new ODEs."""
from interval_profile import *
import experiment as E,compare as C
import numpy as np
class IsolatedRootRing:
 def arb_basis(self):return None
 def evaluate(self,a,basis):return ball(a)
def load(z):return IsolatedRootRing(),table(z)
if __name__=='__main__':
 a=argparse.ArgumentParser()
 for k in ('prior','external','qd','feagin','hairer'):a.add_argument('--'+k,type=Path,required=True)
 a.add_argument('--skip-steps',action='store_true');a=a.parse_args()
 P,X,Y,Z,V=[getattr(a,k).resolve()for k in ('prior','external','qd','feagin','hairer')]
 key='RKResearchERK12-upper20';D=json.load(open('tableau-enclosures.json'));S=gzread('scores.json.gz');s=S[key]
 def hashes(p,N):return {n:sha(p/n)for n in N}
 design={'newOutputs':[key],'scope':'Previously proved exact real p12/s20 upper witness, internal construction; distinct from external author pedigrees. Same-local-step comparison, no stage cost normalization, same five already frozen ODE structures. No fitted scores.',
  'newHashes':hashes(Path('.'),['tableau-enclosures.json','scores.json.gz']),
  'priorHashes':hashes(P,['models.json','references.json.gz','sample.py','models.py','jets.py']),
  'externalHashes':hashes(X,['experiment.py','compare.py']),
  'qdHashes':hashes(Y,['qd-scores.json.gz','qd-observations.json.gz','qd-predictions.json.gz']),
  'feaginHashes':hashes(Z,['feagin12-interval-scores.json.gz','observations.json.gz','predictions.json.gz']),
  'hairerHashes':hashes(V,['scores12.json.gz','observations.json.gz','predictions.json.gz'])}
 dump('empirical-design.json',design)
 sys.path.append(str(P))
 from models import Program,mats,matmul,diag,trans,sympack
 from jets import tay,diffs,rho,wt
 from sample import run,rmserr
 for n in ('Program','mats','matmul','diag','trans','sympack','tay','diffs','rho','wt','run','rmserr'):setattr(E,n,locals()[n])
 E.load=load;E.D={key:D};ctx.prec=448
 if not a.skip_steps:
  tq={q:roundT(D,q)for q in (11,24,53)}
  T={key:(table(D),roundT(D,320),tq,{q:E.rational_ball_table(v)for q,v in tq.items()})}
  R={z['id']:{(v['state'],v['step']):v for v in z['references']}for z in gzread(P/'references.json.gz')}
  O=[];H=[]
  for m in json.load(open(P/'models.json')):
   z,v=E.process(m,T,S,R[m['id']]);O.append(z);H.append(v);gzwrite('observations.json.gz',O);gzwrite('predictions.json.gz',H)
 C.NEW=S;C.S=dict(S)
 for p,n in ((Y,'qd-scores.json.gz'),(Z,'feagin12-interval-scores.json.gz'),(V,'scores12.json.gz')):
  C.S.update({k:v for k,v in gzread(p/n).items()if v['order']==12})
 C.first=lambda k:(C.S[k]['linearOrder'],abs(C.S[k]['firstChainRelativeFloat']))
 C.M=[m['id']for m in json.load(open(P/'models.json'))];C.O={};C.V={};C.C={}
 for p,pre in ((Y,'qd-'),(Z,''),(V,''),(Path('.'),'')):
  for z in gzread(p/(pre+'observations.json.gz')):
   m=z['id']
   if m in C.C:assert C.C[m]==z['contexts']
   C.C[m]=z['contexts']
   for v in z['observations']:
    k=v['method']
    if k in C.S:C.O[m,v['state'],v['step'],k]=v
  for z in gzread(p/(pre+'predictions.json.gz')):
   m=z['id']
   for i,r in enumerate(z['states']):
    for k,ds in r['predictions'].items():
     if k in C.S:
      for j,v in enumerate(ds):C.V[m,i,j,k]=v
 Z0={}
 for mode in ('newVsPrior','all'):
  R={}
  for ch in ('truncation','coefficient','arithmetic','oracleArithmetic','storedArithmetic'):
   rows,info=C.collect(mode,12,ch);R[ch]=dict(info=info,scores=C.summarize(rows))
   if ch in ('truncation','coefficient','oracleArithmetic'):
    print(mode,ch,info,{k:[round(v['skill'],5)if v['skill']is not None else None,round(v['rank'],5)if v['rank']is not None else None]for k,v in R[ch]['scores'].items()},flush=True)
  Z0[mode]=R
 def ratios(k):
  out={}
  for q in (11,24,53):
   d={};valid=0
   for m in C.M:
    X=[]
    for i in range(6):
     for j in range(3):
      u,v=(C.O.get((m,i,j,k0))for k0 in (key,k))
      if u is None or v is None or u['intendedInvalidStages']or v['intendedInvalidStages']:continue
      f,g=(a['format'].get(str(q))for a in (u,v))
      if f is None or g is None or any(f['bad'])or any(g['bad']):continue
      X.append([u['truncation']/v['truncation']]+[f[n]/g[n]if g[n]else float('nan')for n in ('coefficient','arithmetic','oracleArithmetic','totalIncrement')])
    if X:d[m]=np.nanmedian(np.asarray(X),axis=0).tolist();valid+=len(X)
   out[str(q)]={'valid':valid,'modelMedians':d,'medianOfModelMedians':np.nanmedian(list(d.values()),axis=0).tolist()if d else None}
  return out
 O=[v for (m,i,j,k),v in C.O.items()if k==key];assert len(O)==90
 R={'comparison':Z0,'scope':design['scope'],'records':len(O),'invalidIntended':sum(v['intendedInvalidStages']>0 for v in O),
 'maxExactStepAbsDifferenceBound':max(v['exactRadicalStepAbsMaxBound']for v in O),
 'matchedRatios':{k:ratios(k)for k in C.S if k!=key},
 'ratioColumns':['truncation','coefficient','arithmetic','oracleArithmetic','totalIncrement'],
 'formatValidity':{str(q):{'valid':sum(not v['intendedInvalidStages']and str(q)in v['format']and not any(v['format'][str(q)]['bad'])for v in O),'total':len(O)}for q in (11,24,53)},
 'undefinedPredictionCount':sum(any(v.get(n)is None for n in ('principal','twoGrade'))for (m,i,j,k),v in C.V.items()if k==key)}
 gzwrite('empirical-summary.json.gz',R);print('ratios',{k:{q:x['medianOfModelMedians']for q,x in d.items()}for k,d in R['matchedRatios'].items()},'validity',R['formatValidity'],flush=True)
