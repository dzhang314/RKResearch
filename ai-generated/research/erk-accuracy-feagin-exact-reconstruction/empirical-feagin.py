"""Compare exact Feagin formulas with existing frozen high-order data.

Only new Feagin solves are performed. The five independent model structures,
states/steps, reference endpoints, metric definitions and other high-order
formulas were frozen in previous publications.
"""
from feagin import *
from mixed import mixed_load
from algebra import roundT
from core import gzread
import experiment as E
import compare as C
import numpy as np

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--prior',type=Path,required=True);ap.add_argument('--external',type=Path,required=True);ap.add_argument('--qd',type=Path,required=True);ap.add_argument('--skip-steps',action='store_true');ap.add_argument('--resume',action='store_true')
 a=ap.parse_args();P=a.prior.resolve();X=a.external.resolve();Y=a.qd.resolve()
 D=json.load(open('feagin-exact-tables.json'));D.update(json.load(open('feagin12-exact-tables.json')))
 S=gzread('feagin-scores.json.gz');S.update(gzread('feagin12-interval-scores.json.gz'))
 K=sorted(S);assert set(K)==set(D)
 design={'newOutputs':K,'newFormulaPedigrees':['Feagin'],
 'newHashes':{n:sha(n)for n in ('feagin-exact-tables.json','feagin12-exact-tables.json','feagin-scores.json.gz','feagin12-interval-scores.json.gz','feagin-symmetry-certificate.json','feagin12-symmetry-certificate.json')},
 'priorHashes':{n:sha(P/n)for n in ('models.json','references.json.gz','scores.json.gz','observations.json.gz','predictions.json.gz','sample.py','models.py','jets.py')},
 'externalHashes':{n:sha(X/n)for n in ('scores.json.gz','observations.json.gz','predictions.json.gz','experiment.py','compare.py')},
 'qdHashes':{n:sha(Y/n)for n in ('qd-scores.json.gz','qd-observations.json.gz','qd-predictions.json.gz')},
 'scope':'Same-order methods and previously frozen model endpoints; no added ODEs. Feagin10 reconstructed author formula, Feagin12-nearby explicit exact representative of the author family with six independently chosen rational free parameters. These are one broad pedigree, not two. No stage-cost normalization. No score fit.',
 'statesPerMechanism':6,'stepCount':3,'binarySignificandBits':[11,24,53]}
 if a.resume:
  assert json.load(open('empirical-design.json'))==design, 'frozen design changed'
 dump('empirical-design.json',design)
 sys.path.append(str(P))
 from models import Program,mats,matmul,diag,trans,sympack
 from jets import tay,diffs,rho,wt
 from sample import run,rmserr
 for name in ('Program','mats','matmul','diag','trans','sympack','tay','diffs','rho','wt','run','rmserr'):setattr(E,name,locals()[name])
 E.load=mixed_load;E.D=D;ctx.prec=448
 if not a.skip_steps:
  T={}
  for k in K:
   r,t=mixed_load(D[k]);Tq={q:roundT(r,t,q)for q in (11,24,53)}
   T[k]=(E.ball_table(r,t),roundT(r,t,320),Tq,{q:E.rational_ball_table(v)for q,v in Tq.items()})
  refs={z['id']:{(v['state'],v['step']):v for v in z['references']}for z in gzread(P/'references.json.gz')}
  O=gzread('observations.json.gz')if a.resume else [];V=gzread('predictions.json.gz')if a.resume else []
  assert [z['id']for z in O]==[z['id']for z in V]
  for m in json.load(open(P/'models.json')):
   if m['id']in {z['id']for z in O}:continue
   z,v=E.process(m,T,S,refs[m['id']]);O.append(z);V.append(v)
   gzwrite('observations.json.gz',O);gzwrite('predictions.json.gz',V)
 C.NEW=S;C.S={}
 for z in (gzread(P/'scores.json.gz'),gzread(X/'scores.json.gz'),gzread(Y/'qd-scores.json.gz')):
  C.S.update({k:v for k,v in z.items()if v['group']=='published'and v['order']in (10,12)})
 assert not(set(C.S)&set(C.NEW));C.S.update(C.NEW)
 C.first=lambda k:(C.S[k]['linearOrder'],abs(C.S[k]['firstChainRelativeFloat']if 'firstChainRelativeFloat'in C.S[k]else float(Q(C.S[k]['firstChainRelative']))))
 C.M=[m['id']for m in json.load(open(P/'models.json'))];C.O={};C.V={};C.C={}
 for obs,pr in ((gzread(P/'observations.json.gz'),gzread(P/'predictions.json.gz')),
    (gzread(X/'observations.json.gz'),gzread(X/'predictions.json.gz')),
    (gzread(Y/'qd-observations.json.gz'),gzread(Y/'qd-predictions.json.gz')),
    (gzread('observations.json.gz'),gzread('predictions.json.gz'))):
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
      ix=(m,i,j,k);assert ix not in C.V
      C.V[ix]=v
 def ratios(a,b):
  U={}
  for q in (11,24,53):
   V={}
   for m in C.M:
    A=[]
    for i in range(6):
     for j in range(3):
      x,y=(C.O[m,i,j,k]for k in (a,b));f,g=(z['format'][str(q)]for z in (x,y))
      assert not(x['intendedInvalidStages']or y['intendedInvalidStages']or any(f['bad'])or any(g['bad']))
      A.append([x['truncation']/y['truncation']]+[f[k]/g[k] if g[k] else float('nan')for k in ('coefficient','arithmetic','oracleArithmetic','totalIncrement')])
    V[m]=np.nanmedian(np.asarray(A),axis=0).tolist()
   U[str(q)]={'modelMedians':V,'medianOfModelMedians':np.nanmedian(list(V.values()),axis=0).tolist()}
  return U
 results={}
 for p in (10,12):
  W={}
  for mode in ('newVsPrior','all'):
   V={}
   for ch in ('truncation','coefficient','arithmetic','oracleArithmetic','storedArithmetic'):
    rows,info=C.collect(mode,p,ch);V[ch]=dict(info=info,scores=C.summarize(rows))
    if ch in ('truncation','coefficient','oracleArithmetic'):
     print(p,mode,ch,info,{k:[round(v['skill'],5)if v['skill']is not None else None,round(v['rank'],5)if v['rank']is not None else None]for k,v in V[ch]['scores'].items()},flush=True)
   W[mode]=V
  results[str(p)]=W
 newobserved=[v for (m,i,j,k),v in C.O.items()if k in C.NEW]
 assert len(newobserved)==2*len(C.M)*6*3
 Z={'comparison':results,'methods':{k:{n:v[n]for n in ('family','group','order','stages','relativeNorms','conventionalNorms','linearOrder','firstChainRelativeFloat')} for k,v in C.S.items()},
 'matchedRatios':{a+'/'+b:ratios(a,b)for a,b in (('Feagin10','Stepanov10'),('Feagin10','HeHuangQD10'),('Feagin12-nearby','HeHuangQD12'))},
 'ratioColumns':['truncation','coefficient','arithmetic','oracleArithmetic','totalIncrement'],
 'records':len(newobserved),
 'maxExactRadicalStepAbsDifferenceBound':max(v['exactRadicalStepAbsMaxBound']for v in newobserved),
 'undefinedPredictionCount':sum(any(v.get(t)is None for t in ('principal','twoGrade'))for (m,i,j,k),v in C.V.items()if k in C.NEW),
 'scope':design['scope']}
 gzwrite('empirical-summary.json.gz',Z)
 print('p10 and p12 matched ratios:',{k:{q:v['medianOfModelMedians']for q,v in T.items()}for k,T in Z['matchedRatios'].items()},flush=True)
 print('covered',len(Z['methods']),'methods',Z['records'],'new records',flush=True)
if __name__=='__main__':main()
