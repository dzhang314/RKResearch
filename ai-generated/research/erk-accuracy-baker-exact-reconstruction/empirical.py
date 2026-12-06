"""Add the exact nearby Baker output to the existing order-ten holdout."""
from reconstruct import *
from core import gzread
from algebra import roundT
import experiment as E,compare as C
import numpy as np
if __name__=='__main__':
 a=argparse.ArgumentParser()
 for k in ('prior','external','qd','feagin','hairer'):a.add_argument('--'+k,type=Path,required=True)
 a.add_argument('--skip-steps',action='store_true');a=a.parse_args()
 P,X,Y,Z,H=[getattr(a,k).resolve()for k in ('prior','external','qd','feagin','hairer')]
 key='Baker10-nearby';D=gzread('exact-tables.json.gz');S=gzread('scores.json.gz')
 def hashes(p,N):return {n:sha(p/n)for n in N}
 design={'newOutputs':[key],'scope':'Exact nearby high output of Baker RK-Aid 21-stage formula, not exact original optimized values, no distinct embedded9 claimed. No new models, same-step comparison, no stage/RHS cost normalization, no fitted score.',
  'newHashes':hashes(Path('.'),['exact-tables.json.gz','scores.json.gz','certificate.json','embedded-rank.json']),
  'priorHashes':hashes(P,['models.json','references.json.gz','scores.json.gz','observations.json.gz','predictions.json.gz','sample.py','models.py','jets.py']),
  'externalHashes':hashes(X,['scores.json.gz','observations.json.gz','predictions.json.gz','experiment.py','compare.py']),
  'qdHashes':hashes(Y,['qd-scores.json.gz','qd-observations.json.gz','qd-predictions.json.gz']),
  'feaginHashes':hashes(Z,['feagin-scores.json.gz','observations.json.gz','predictions.json.gz']),
  'hairerHashes':hashes(H,['interval-scores10.json.gz','scores-curtis.json.gz','observations.json.gz','predictions.json.gz'])}
 dump('empirical-design.json',design)
 sys.path.append(str(P))
 from models import Program,mats,matmul,diag,trans,sympack
 from jets import tay,diffs,rho,wt
 from sample import run,rmserr
 for n in ('Program','mats','matmul','diag','trans','sympack','tay','diffs','rho','wt','run','rmserr'):setattr(E,n,locals()[n])
 E.D=D;ctx.prec=448
 if not a.skip_steps:
  ring,T=load(D[key]);V={q:roundT(ring,T,q)for q in (11,24,53)}
  T={key:(E.ball_table(ring,T),roundT(ring,T,320),V,{q:E.rational_ball_table(v)for q,v in V.items()})}
  refs={z['id']:{(v['state'],v['step']):v for v in z['references']}for z in gzread(P/'references.json.gz')}
  O=[];V0=[]
  for m in json.load(open(P/'models.json')):
   z,v=E.process(m,T,S,refs[m['id']]);O.append(z);V0.append(v);gzwrite('observations.json.gz',O);gzwrite('predictions.json.gz',V0)
 C.NEW=S;C.S=dict(S)
 for p,n in ((P,'scores.json.gz'),(X,'scores.json.gz'),(Y,'qd-scores.json.gz'),(Z,'feagin-scores.json.gz'),(H,'interval-scores10.json.gz'),(H,'scores-curtis.json.gz')):
  C.S.update({k:v for k,v in gzread(p/n).items()if v['order']==10 and v['group']in ('published','published-family-member')})
 C.first=lambda k:(C.S[k]['linearOrder'],abs(C.S[k]['firstChainRelativeFloat']if 'firstChainRelativeFloat'in C.S[k]else float(Q(C.S[k]['firstChainRelative']))))
 C.M=[m['id']for m in json.load(open(P/'models.json'))];C.O={};C.V={};C.C={}
 for p,pre in ((P,''),(X,''),(Y,'qd-'),(Z,''),(H,''),(Path('.'),'')):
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
 old={k:v['family']for k,v in C.S.items()};W={}
 for gp in ('author-pedigree','combined-symmetry-pedigree'):
  if gp=='combined-symmetry-pedigree':
   for k,v in C.S.items():
    if v['family']in ('Feagin','Hairer-Ono'):v['family']='shared-m-symmetry'
  Z0={}
  for mode in ('newVsPrior','all'):
   R={}
   for ch in ('truncation','coefficient','arithmetic','oracleArithmetic','storedArithmetic'):
    rows,info=C.collect(mode,10,ch);R[ch]=dict(info=info,scores=C.summarize(rows))
    if ch in ('truncation','coefficient','oracleArithmetic'):print(gp,mode,ch,info,{k:[round(v['skill'],5)if v['skill']is not None else None,round(v['rank'],5)if v['rank']is not None else None]for k,v in R[ch]['scores'].items()},flush=True)
   Z0[mode]=R
  W[gp]=Z0
 for k in C.S:C.S[k]['family']=old[k]
 def ratio(k):
  U={}
  for q in (11,24,53):
   V={}
   for m in C.M:
    X=[]
    for i in range(6):
     for j in range(3):
      u,v=(C.O[m,i,j,k0]for k0 in (key,k));f,g=(a['format'].get(str(q))for a in (u,v))
      if f is None or g is None or u['intendedInvalidStages']or v['intendedInvalidStages']or any(f['bad'])or any(g['bad']):continue
      X.append([u['truncation']/v['truncation']]+[f[k]/g[k]if g[k]else float('nan')for k in ('coefficient','arithmetic','oracleArithmetic','totalIncrement')])
    if X:V[m]=np.nanmedian(np.asarray(X),axis=0).tolist()
   U[str(q)]={'modelMedians':V,'medianOfModelMedians':np.nanmedian(list(V.values()),axis=0).tolist()if V else None}
  return U
 O=[v for (m,i,j,k),v in C.O.items()if k==key];assert len(O)==90
 R={'comparison':W,'scope':design['scope'],'records':len(O),'methods':sorted(C.S), 'formatValidity':{str(q):sum(not v['intendedInvalidStages']and str(q)in v['format']and not any(v['format'][str(q)]['bad'])for v in O)for q in (11,24,53)},
 'maxExactStepAbsDifferenceBound':max(v['exactRadicalStepAbsMaxBound']for v in O),
 'matchedRatios':{k:ratio(k)for k in C.S if k!=key},'ratioColumns':['truncation','coefficient','arithmetic','oracleArithmetic','totalIncrement'],
 'undefinedPredictionCount':sum(any(v.get(n)is None for n in ('principal','twoGrade'))for (m,i,j,k),v in C.V.items()if k==key)}
 gzwrite('empirical-summary.json.gz',R)
 print('q53 medians',{k:v['53']['medianOfModelMedians']for k,v in R['matchedRatios'].items()},'valid',R['formatValidity'],flush=True)
