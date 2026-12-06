"""Only new Hairer/Ono/Curtis outputs, reusing the frozen five-model panel."""
from reconstruct import *
from core import gzread
from algebra import roundT
import experiment as E, compare as C
from collections import defaultdict
import numpy as np
def main():
 a=argparse.ArgumentParser()
 for k in ('prior','external','qd','feagin'):a.add_argument('--'+k,type=Path,required=True)
 a.add_argument('--skip-steps',action='store_true');a.add_argument('--resume',action='store_true')
 a=a.parse_args();P,X,Y,Z=[getattr(a,k).resolve()for k in ('prior','external','qd','feagin')]
 names=('exact-tables.json','exact-tables12.json','exact-tables-curtis.json')
 D={};S={}
 for p in names:D.update(json.load(open(p)))
 for p in ('interval-scores10.json.gz','scores12.json.gz','scores-curtis.json.gz'):S.update(gzread(p))
 assert set(D)==set(S);K=sorted(D)
 def hashes(p,N):return {n:sha(p/n)for n in N}
 design={'newOutputs':K,'newPedigrees':['Hairer-Ono','Curtis'],
  'newHashes':hashes(Path('.'),[*names,'interval-scores10.json.gz','scores12.json.gz','scores-curtis.json.gz','short-certificates10.json','symmetry-certificate12.json','symmetry-certificate-curtis.json']),
  'priorHashes':hashes(P,['models.json','references.json.gz','scores.json.gz','observations.json.gz','predictions.json.gz','sample.py','models.py','jets.py']),
  'externalHashes':hashes(X,['scores.json.gz','observations.json.gz','predictions.json.gz','experiment.py','compare.py']),
  'qdHashes':hashes(Y,['qd-scores.json.gz','qd-observations.json.gz','qd-predictions.json.gz']),
  'feaginHashes':hashes(Z,['feagin-scores.json.gz','feagin12-interval-scores.json.gz','observations.json.gz','predictions.json.gz']),
  'scope':'Fixed local step comparison, no new ODEs and no stage-cost normalization. Hairer10-nearby exact family representative; Ono10,Ono12,Curtis10 reconstruct named source data to full precision. Hairer/Ono grouped together; alternative sensitivity merges Feagin into this group. No score fit.'}
 if a.resume:assert json.load(open('empirical-design.json'))==design
 dump('empirical-design.json',design)
 sys.path.append(str(P))
 from models import Program,mats,matmul,diag,trans,sympack
 from jets import tay,diffs,rho,wt
 from sample import run,rmserr
 for n in ('Program','mats','matmul','diag','trans','sympack','tay','diffs','rho','wt','run','rmserr'):setattr(E,n,locals()[n])
 E.D=D;ctx.prec=448
 if not a.skip_steps:
  T={}
  for k in K:
   r,t=load(D[k]);V={q:roundT(r,t,q)for q in (11,24,53)}
   T[k]=(E.ball_table(r,t),roundT(r,t,320),V,{q:E.rational_ball_table(v)for q,v in V.items()})
  refs={z['id']:{(v['state'],v['step']):v for v in z['references']}for z in gzread(P/'references.json.gz')}
  O=gzread('observations.json.gz')if a.resume else [];V=gzread('predictions.json.gz')if a.resume else []
  assert [z['id']for z in O]==[z['id']for z in V]
  for m in json.load(open(P/'models.json')):
   if m['id']in {z['id']for z in O}:continue
   z,v=E.process(m,T,S,refs[m['id']]);O.append(z);V.append(v);gzwrite('observations.json.gz',O);gzwrite('predictions.json.gz',V)
 C.NEW=S;C.S={}
 for z in (gzread(P/'scores.json.gz'),gzread(X/'scores.json.gz'),gzread(Y/'qd-scores.json.gz')):
  C.S.update({k:v for k,v in z.items()if v['group']=='published'and v['order']in (10,12)})
 for z in (gzread(Z/'feagin-scores.json.gz'),gzread(Z/'feagin12-interval-scores.json.gz')):C.S.update(z)
 assert not(set(C.S)&set(S));C.S.update(S)
 C.first=lambda k:(C.S[k]['linearOrder'],abs(C.S[k]['firstChainRelativeFloat']if 'firstChainRelativeFloat'in C.S[k]else float(Q(C.S[k]['firstChainRelative']))))
 C.M=[m['id']for m in json.load(open(P/'models.json'))];C.O={};C.V={};C.C={}
 for o,v in ((P,'') ,(X,''),(Y,'qd-'),(Z,''),(Path('.'),'')):
  for z in gzread(o/(v+'observations.json.gz')):
   m=z['id']
   if m in C.C:assert C.C[m]==z['contexts']
   C.C[m]=z['contexts']
   for r in z['observations']:
    k=r['method']
    if k not in C.S:continue
    ix=(m,r['state'],r['step'],k);assert ix not in C.O;C.O[ix]=r
  for z in gzread(o/(v+'predictions.json.gz')):
   m=z['id']
   for i,r in enumerate(z['states']):
    for k,ds in r['predictions'].items():
     if k not in C.S:continue
     for j,r0 in enumerate(ds):
      ix=(m,i,j,k);assert ix not in C.V;C.V[ix]=r0
 saved={k:v['family']for k,v in C.S.items()};obs=[v for (m,i,j,k),v in C.O.items()if k in C.NEW]
 assert len(obs)==len(C.NEW)*len(C.M)*6*3
 R={}
 for group in ('author-pedigree','combined-symmetry-pedigree'):
  if group=='combined-symmetry-pedigree':
   for k,v in C.S.items():
    if v['family']in ('Feagin','Hairer-Ono'):v['family']='shared-m-symmetry'
  G={}
  for p in (10,12):
   H={}
   for mode in ('newVsPrior','all'):
    W={}
    for ch in ('truncation','coefficient','arithmetic','oracleArithmetic','storedArithmetic'):
     rows,info=C.collect(mode,p,ch);W[ch]={'info':info,'scores':C.summarize(rows)}
     if ch=='truncation' and mode=='all':
      print(group,p,info,{k:[round(v['skill'],5),round(v['rank'],5)]for k,v in W[ch]['scores'].items()if v['skill']is not None},flush=True)
    H[mode]=W
   G[str(p)]=H
  R[group]=G
 for k in C.S:C.S[k]['family']=saved[k]
 def ratios(a,b):
  U={}
  for q in (11,24,53):
   V={}
   for m in C.M:
    A=[]
    for i in range(6):
     for j in range(3):
      x,y=(C.O[m,i,j,k]for k in (a,b));f,g=(v['format'][str(q)]for v in (x,y))
      assert not(x['intendedInvalidStages']or y['intendedInvalidStages']or any(f['bad'])or any(g['bad']))
      A.append([x['truncation']/y['truncation']]+[f[k]/g[k]if g[k]else float('nan')for k in ('coefficient','arithmetic','oracleArithmetic','totalIncrement')])
    V[m]=np.nanmedian(np.asarray(A),axis=0).tolist()
   U[str(q)]={'modelMedians':V,'medianOfModelMedians':np.nanmedian(list(V.values()),axis=0).tolist()}
  return U
 pairs=[('Ono10','Hairer10-nearby'),('Ono10','Stepanov10'),('Curtis10','Stepanov10'),('Ono12','Feagin12-nearby'),('Ono12','HeHuangQD12')]
 Z={'records':len(obs),'maxExactRadicalStepAbsDifferenceBound':max(v['exactRadicalStepAbsMaxBound']for v in obs),
  'undefinedPredictionCount':sum(any(v.get(i)is None for i in ('principal','twoGrade'))for (m,i,j,k),v in C.V.items()if k in C.NEW),
  'methods':{k:{n:v[n]for n in ('order','family','group','stages','relativeNorms','conventionalNorms','linearOrder','firstChainRelativeFloat')}for k,v in C.S.items()},
  'comparison':R,'matchedRatios':{a+'/'+b:ratios(a,b)for a,b in pairs},
  'ratioColumns':['truncation','coefficient','arithmetic','oracleArithmetic','totalIncrement'],'scope':design['scope']}
 gzwrite('empirical-summary.json.gz',Z)
 print('q53 matched medians',{k:v['53']['medianOfModelMedians']for k,v in Z['matchedRatios'].items()},flush=True)
 print('new records',Z['records'],'missing predictions',Z['undefinedPredictionCount'],flush=True)
if __name__=='__main__':main()
