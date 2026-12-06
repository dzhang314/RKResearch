"""Add QD formula family to already frozen geometric-continuum data."""
from qd import *
from core import gzread
import experiment as E
import compare as C
from collections import defaultdict
from copy import deepcopy
import numpy as np
def main():
 ap=argparse.ArgumentParser()
 ap.add_argument('--prior',required=True,type=Path);ap.add_argument('--external',required=True,type=Path);ap.add_argument('--skip-steps',action='store_true')
 a=ap.parse_args()
 # Enough exact high precision reference floor to measure p12 on the same
 # dyadic h panel. The p4 reconstruction is classical and excluded.
 P=a.prior.resolve();X=a.external.resolve();D=json.load(open('qd-exact-tables.json'));S=gzread('qd-scores.json.gz');K=[k for k,z in S.items()if z['order']in (6,8,10,12)]
 assert all(k in D for k in K)
 design={'newOutputs':K,'newPedigrees':['He-Huang QD'],
  'priorHashes':{n:sha(P/n)for n in ('models.json','references.json.gz','scores.json.gz','observations.json.gz','predictions.json.gz','sample.py','models.py','jets.py')},
  'externalHashes':{n:sha(X/n)for n in ('scores.json.gz','observations.json.gz','predictions.json.gz','experiment.py','compare.py')},
  'newHashes':{n:sha(n)for n in ('qd-exact-tables.json','qd-audit.json','qd-independent-replay.json','qd-scores.json.gz')},
  'scope':'Same-order methods and exact previously frozen model endpoints; no new ODE counts. QD p6,8,10 distinct-pedigree old comparators with same steps; p12 descriptive only. QD p4 identical classical not counted. No stage-cost normalization; record active stages.',
  'statesPerMechanism':6,'stepCount':3,'q':[11,24,53]}
 dump('qd-empirical-design.json',design)
 sys.path.append(str(P))
 from models import Program,mats,matmul,diag,trans,sympack
 from jets import tay,diffs,rho,wt
 from sample import run,rmserr
 for name in ('Program','mats','matmul','diag','trans','sympack','tay','diffs','rho','wt','run','rmserr'):setattr(E,name,locals()[name])
 E.D={k:D[k]for k in K};ctx.prec=448
 if not a.skip_steps:
  T={}
  for k in K:
   r,t=load(D[k]);Tq={q:roundT(r,t,q)for q in (11,24,53)}
   T[k]=(E.ball_table(r,t),roundT(r,t,320),Tq,{q:E.rational_ball_table(v)for q,v in Tq.items()})
  refs={z['id']:{(v['state'],v['step']):v for v in z['references']}for z in gzread(P/'references.json.gz')}
  O=[];V=[]
  for m in json.load(open(P/'models.json')):
   z,v=E.process(m,T,{k:S[k]for k in K},refs[m['id']]);O.append(z);V.append(v)
  gzwrite('qd-observations.json.gz',O);gzwrite('qd-predictions.json.gz',V)
 # Reuse frozen previous data and perform comparisons using inherited
 # analysis functions. Different broad formula pedigrees weighted equally.
 C.NEW={k:S[k]for k in K};C.S={}
 for z in (gzread(P/'scores.json.gz'),gzread(X/'scores.json.gz')):
  C.S.update({k:v for k,v in z.items()if v['group']=='published'and v['order']in (6,8,10)})
 assert not(set(C.S)&set(C.NEW))
 C.S.update(C.NEW)
 C.first=lambda k: (C.S[k]['linearOrder'],abs(C.S[k]['firstChainRelativeFloat']if 'firstChainRelativeFloat'in C.S[k]else float(Q(C.S[k]['firstChainRelative']))))
 C.M=[m['id']for m in json.load(open(P/'models.json'))];C.O={};C.V={};C.C={}
 for obs,pr in ((gzread(P/'observations.json.gz'),gzread(P/'predictions.json.gz')),
                 (gzread(X/'observations.json.gz'),gzread(X/'predictions.json.gz')),
                 (gzread('qd-observations.json.gz'),gzread('qd-predictions.json.gz'))):
  for z in obs:
   m=z['id']
   if m in C.C:assert C.C[m]==z['contexts']
   C.C[m]=z['contexts']
   for v in z['observations']:
    k=v['method']
    if k not in C.S:continue
    ix=(m,v['state'],v['step'],k);assert ix not in C.O
    C.O[ix]=v
  for z in pr:
   m=z['id']
   for i,r in enumerate(z['states']):
    for k,ds in r['predictions'].items():
     if k not in C.S:continue
     for j,v in enumerate(ds):
      ix=(m,i,j,k);assert ix not in C.V;C.V[ix]=v
 Y={}
 for p in (6,8,10):
  V={}
  for ch in ('truncation','coefficient','arithmetic','oracleArithmetic','storedArithmetic'):
   rows,info=C.collect('newVsPrior',p,ch);V[ch]=dict(info=info,scores=C.summarize(rows))
   if ch in ('truncation','coefficient','oracleArithmetic'):
    print(p,ch,info,{k:[round(v['skill'],5)if v['skill']is not None else None,round(v['rank'],5)if v['rank']is not None else None]for k,v in V[ch]['scores'].items()},flush=True)
  Y[str(p)]=V
 # Descriptive formula comparisons, not "better method" overall.
 ratios={}
 def profiles(k):
  T=[(m,v)for (m,i,j,u),v in C.O.items()if u==k]
  E={'order':C.S[k]['order'],'stages':C.S[k]['stages'],'truncationRange':[min(v['truncation']for m,v in T),max(v['truncation']for m,v in T)],
     'byFormat':{}}
  for q in (11,24,53):
   V=[(v,v['format'][str(q)])for m,v in T if not v['intendedInvalidStages']and str(q)in v['format']and not any(v['format'][str(q)]['bad'])]
   E['byFormat'][str(q)]={'valid':len(V),'invalid':len(T)-len(V),'medianCoefficientVsTruncation':float(np.median([w['coefficient']/v['truncation']for v,w in V])),
         'medianArithmeticVsTruncation':float(np.median([w['arithmetic']/v['truncation']for v,w in V]))}
  return E
 for q in (11,24,53):
  V={}
  for m in C.M:
   A=[]
   for i in range(6):
    for j in range(3):
     x,y=(C.O[m,i,j,k]for k in ('HeHuangQD10','Stepanov10'));f,g=(z['format'][str(q)]for z in (x,y))
     assert not(x['intendedInvalidStages']or y['intendedInvalidStages']or any(f['bad'])or any(g['bad']))
     A.append([x['truncation']/y['truncation']]+[f[k]/g[k]for k in ('coefficient','arithmetic','oracleArithmetic','totalIncrement')])
   V[m]=np.median(np.asarray(A),axis=0).tolist()
  ratios[str(q)]={'modelMedians':V,'medianOfModelMedians':np.median(list(V.values()),axis=0).tolist()}
 Z={'newVsPrior':Y,'profiles':{k:profiles(k)for k in K},'p10QDDividedByStepanov':ratios,
    'ratioCols':['truncation','coefficient','arithmetic','oracleArithmetic','totalIncrement'],
    'records':sum(k in C.NEW for m,i,j,k in C.O),
    'maxExactRadicalStepAbsDifferenceBound':max(v['exactRadicalStepAbsMaxBound']for (m,i,j,k),v in C.O.items()if k in C.NEW),
    'undefinedPredictionCount':sum(any(v.get(t)is None for t in ('principal','twoGrade'))for (m,i,j,k),v in C.V.items()if k in C.NEW)}
 gzwrite('qd-empirical-summary.json.gz',Z)
 print('p10 ratio',ratios,'QD summaries',Z['profiles'],flush=True)
if __name__=='__main__':main()
