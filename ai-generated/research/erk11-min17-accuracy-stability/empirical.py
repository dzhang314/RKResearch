"""Compare the exact minimum17 ERK11 tableau with pinned larger controls."""
from interval_profile import *
from rounding_margin import MarginAudit
import experiment as E,compare as C
import numpy as np,sys
class IntervalRing:
 def arb_basis(self):return None
 def evaluate(self,a,basis):return ball(a)
def load(z):return IntervalRing(),table(z)
def I_table(V):return tuple(tuple(ball(x)for x in row)for row in V[0]),tuple(ball(x)for x in V[1])
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--prior',required=True,type=Path);a.add_argument('--external',required=True,type=Path);a.add_argument('--catalog',required=True,type=Path);a.add_argument('--skip-steps',action='store_true');a=a.parse_args()
 P,X,Y=[getattr(a,k).resolve()for k in ('prior','external','catalog')];key='RKResearchERK11-min17';D=all_tables(Y);S=gzread('scores.json.gz');assert set(S)==set(D)
 design={'newOutputs':list(D),'scope':'Same-step comparison of four exact internal order-eleven constructions, three broad design pedigrees. No new ODEs, no external-family count and no stage-cost normalization. Exact coefficient intervals; one unresolved |tap|<1e-190 is handled with operation margin proof and interval signed leakage predictions.',
 'priorHashes':{n:sha(P/n)for n in ('models.json','references.json.gz','sample.py','models.py','jets.py')},'externalHashes':{n:sha(X/n)for n in ('experiment.py','compare.py')},
 'catalogHash':sha(Y/'tableaux.json.gz'),'newHashes':{n:sha(n)for n in ('tableau-enclosures.json','scores.json.gz')}}
 dump('empirical-design.json',design)
 sys.path.append(str(P))
 from models import Program,mats,matmul,diag,trans,sympack
 from jets import tay,diffs,rho,wt
 from sample import run,rmserr,rep,valid
 for n in ('Program','mats','matmul','diag','trans','sympack','tay','diffs','rho','wt','rmserr'):setattr(E,n,locals()[n])
 audit=MarginAudit(run,rep,valid);E.run=audit;E.load=load;E.D=D;ctx.prec=448
 if not a.skip_steps:
  T={}
  for k,z in D.items():
   v,I,X1=rounding(z,320)
   if X1:audit.register(v,X1[(11,10)])
   R={};B={}
   for q in (11,24,53):
    r,i,e=rounding(z,q);R[q]=r;B[q]=I_table(i)
    if e:audit.register(r,e[(11,10)])
   T[k]=(table(z),v,R,B)
  refs={m['id']:{(v['state'],v['step']):v for v in m['references']}for m in gzread(P/'references.json.gz')}
  O=[];V=[]
  for m in json.load(open(P/'models.json')):
   z,v=E.process(m,T,S,refs[m['id']]);O.append(z);V.append(v)
   gzwrite('observations.json.gz',O);gzwrite('predictions.json.gz',V);dump('rounding-margin.json',audit.result())
 C.NEW={key:S[key]};C.S=S;C.first=lambda k:(C.S[k]['linearOrder'],abs(C.S[k]['firstChainRelativeFloat']))
 C.M=[m['id']for m in json.load(open(P/'models.json'))];C.O={};C.V={};C.C={}
 for z in gzread('observations.json.gz'):
  m=z['id'];C.C[m]=z['contexts']
  for v in z['observations']:C.O[m,v['state'],v['step'],v['method']]=v
 for z in gzread('predictions.json.gz'):
  m=z['id']
  for i,r in enumerate(z['states']):
   for k,ds in r['predictions'].items():
    for j,v in enumerate(ds):C.V[m,i,j,k]=v
 R={}
 for mode in ('newVsPrior','all'):
  W={}
  for ch in ('truncation','coefficient','arithmetic','oracleArithmetic','storedArithmetic'):
   rows,info=C.collect(mode,11,ch);W[ch]=dict(info=info,scores=C.summarize(rows))
   if ch in ('truncation','coefficient','oracleArithmetic'):print(mode,ch,info,{k:[round(v['skill'],5)if v['skill']is not None else None,round(v['rank'],5)if v['rank']is not None else None]for k,v in W[ch]['scores'].items()},flush=True)
  R[mode]=W
 def ratio(k):
  U={}
  for q in (11,24,53):
   D0={};valid=0
   for m in C.M:
    W=[]
    for i in range(6):
     for j in range(3):
      x,y=(C.O.get((m,i,j,v))for v in (key,k))
      if x is None or y is None or x['intendedInvalidStages']or y['intendedInvalidStages']:continue
      f,g=(v['format'].get(str(q))for v in (x,y))
      if f is None or g is None or any(f['bad'])or any(g['bad']):continue
      W.append([x['truncation']/y['truncation']]+[f[n]/g[n]if g[n]else float('nan')for n in ('coefficient','arithmetic','oracleArithmetic','totalIncrement')])
    if W:D0[m]=np.nanmedian(np.asarray(W),axis=0).tolist();valid+=len(W)
   U[str(q)]={'valid':valid,'modelMedians':D0,'medianOfModelMedians':np.nanmedian(list(D0.values()),axis=0).tolist()if D0 else None}
  return U
 O={k:[v for (m,i,j,u),v in C.O.items()if u==k]for k in C.S}
 Z={'comparison':R,'scope':design['scope'],'recordCount':sum(map(len,O.values())),'matchedRatios':{k:ratio(k)for k in C.S if k!=key},
 'ratioColumns':['truncation','coefficient','arithmetic','oracleArithmetic','totalIncrement'],
 'profileValidity':{k:{'count':len(v),'intendedValid':sum(not u['intendedInvalidStages']for u in v),
  'formatValid':{str(q):sum(not u['intendedInvalidStages']and str(q)in u['format']and not any(u['format'][str(q)]['bad'])for u in v)for q in (11,24,53)}}for k,v in O.items()},
 'maxExactStepAbsDifferenceBound':max(v['exactRadicalStepAbsMaxBound']for v in O[key]),
 'roundingMarginSummary':json.load(open('rounding-margin.json'))}
 gzwrite('empirical-summary.json.gz',Z)
 print('q53 ratios',{k:v['53']['medianOfModelMedians']for k,v in Z['matchedRatios'].items()},'validity',Z['profileValidity'],flush=True)
