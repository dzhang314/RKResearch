"""No-fit held-out method comparison; all reference/old observations reused."""
import json,math,argparse,itertools
from collections import Counter,defaultdict
from pathlib import Path
import numpy as np
from core import Q,gzread,gzwrite,sha,dump

def logratio(a,b):
 if a is None or b is None or a<=0 or b<=0:return None
 return math.log2(a)-math.log2(b)
def compare(a,b):
 if a is None or b is None:return None,None
 return logratio(a,b),(a>b)-(a<b)
def ordered(ka,a,kb,b):
 if ka!=kb:return None,(kb>ka)-(kb<ka)
 return compare(a,b)
def score(k):
 z=S[k];return {normal+'/'+nm:val for normal in ('conventionalNorms','relativeNorms')for nm,val in z[normal].items()}
def first(k):
 z=S[k];return z['linearOrder'],abs(z['firstChainRelativeFloat']if k in NEW else float(Q(z['firstChainRelative'])))
def ratio_coefficient_scores(a,b,q,pa,pb):
 A,B=(S[k]['format'][str(q)]for k in (a,b))
 x,y=(float(Q(z['leadingMagnitude']))for z in (A,B))
 return {'leadingGradeMagnitude':ordered(A['leadingGrade'],x,B['leadingGrade'],y),
         'signedLeak3':compare(pa['signedLeak3/'+str(q)],pb['signedLeak3/'+str(q)])}

def collect(mode,p,ch):
 names=[k for k,z in S.items()if z['order']==p]
 def select(a,b):
  n=int(a in NEW)+int(b in NEW)
  return (mode=='priorOnly' and n==0 or mode=='newVsPrior' and n==1 or
          mode=='containsNew'and n>=1 or mode=='newOnly'and n==2 or mode=='all')
 group=defaultdict(list)
 for a,b in itertools.combinations(sorted(names),2):
  f,g=sorted((S[a]['family'],S[b]['family']))
  if f!=g and select(a,b):group[f,g].append((a,b))
 rows=[];counts=Counter()
 if not group:return rows,{}
 for m in M:
  for fam,ps in group.items():
   W=1/(len(M)*len(group)*len(ps))
   for a,b in ps:
    for j in range(3):
     if ch=='truncation':
      for i in range(6):
       r={'model':m,'familyPair':fam,'formulaPair':(a,b),'step':j,'q':None,'w':W/18,'truth':None,'pred':None}
       counts['planned']+=1
       A,B=O.get((m,i,j,a)),O.get((m,i,j,b))
       if not A or not B or A['intendedInvalidStages'] or B['intendedInvalidStages']:
        counts['invalidOrMissing']+=1;rows.append(r);continue
       r['truth']=compare(A['truncation'],B['truncation'])
       v,w=V[m,i,j,a],V[m,i,j,b]
       P={k:compare(u,score(b)[k])for k,u in score(a).items()}
       for k in ('principal','twoGrade'):P[k]=compare(v[k],w[k])
       P['linearOrderThenMagnitude']=ordered(*first(a),*first(b))
       r['pred']=P
       rows.append(r)
     elif ch=='coefficient':
      for i in range(6):
       for q in (11,24,53):
        r={'model':m,'familyPair':fam,'formulaPair':(a,b),'step':j,'q':q,'w':W/54,'truth':None,'pred':None}
        counts['planned']+=1
        A,B=O.get((m,i,j,a)),O.get((m,i,j,b))
        v,w=(V[m,i,j,k]for k in (a,b))
        if not A or not B or A['intendedInvalidStages'] or B['intendedInvalidStages']:
         counts['invalidOrMissing']+=1;rows.append(r);continue
        A,B=(z['format'].get(str(q))for z in (A,B))
        if not A or not B or A['bad'][0] or B['bad'][0]:
         counts['invalidOrMissing']+=1;rows.append(r);continue
        r['truth']=compare(A['coefficient'],B['coefficient'])
        r['pred']=ratio_coefficient_scores(a,b,q,v,w)
        rows.append(r)
     else:
      for q in (11,24,53):
       r={'model':m,'familyPair':fam,'formulaPair':(a,b),'step':j,'q':q,'w':W/9,'truth':None,'pred':None}
       counts['planned']+=1
       Ac,A,B=[],[],None
       for k in (a,b):
        Z=[O.get((m,i,j,k))for i in range(6)]
        if any(v is None or v['intendedInvalidStages']for v in Z):break
        Z=[v['format'].get(str(q))for v in Z]
        mask=[1,2] if ch in ('arithmetic','storedArithmetic')else [1,3]
        if any(v is None or any(v['bad'][l]for l in mask)for v in Z):break
        col={'arithmetic':'arithmeticNormalized','oracleArithmetic':'oracleNormalized','storedArithmetic':'storedArithmetic'}[ch]
        Ac.append(math.sqrt(sum(v[col]**2 for v in Z)/6))
       if len(Ac)!=2:
        counts['invalidOrMissing']+=1;rows.append(r);continue
       r['truth']=compare(*Ac)
       A,B=(S[k]['format'][str(q)]for k in (a,b))
       rho=sum(z[str(q)]['rho']for z in C[m])/6
       e=lambda z:math.sqrt((float(Q(z['outputEnergySquared']))+rho*float(Q(z['stageEnergySquared']))+float(Q(z['storeEnergySquared'])))/6)
       r['pred']={k:compare(A[k],B[k])for k in ('K0','sumB','maxA','pathUnitMajorant')}
       r['pred']['contextEnergy']=compare(e(A),e(B))
       rows.append(r)
 info={'rows':len(rows),'numericallyValidRows':len(rows)-counts['invalidOrMissing'],'formulaPairs':sum(map(len,group.values())),'pedigreePairs':len(group),'methods':len({k for ps in group.values()for a,b in ps for k in (a,b)})}
 return rows,info

def metric(rows,k):
 fitW=base=err=rankW=rank=validW=0.;nfit=nrank=0
 tot=sum(r['w']for r in rows)
 for r in rows:
  if r['truth'] is None:continue
  w=r['w'];validW+=w
  y,yd=r['truth'];p,pd=r['pred'][k]
  if y is not None and p is not None:
   base+=w*y*y;err+=w*(y-p)**2;fitW+=w;nfit+=1
  if pd is not None and yd and (y is None or abs(y)>1e-12):
   rank+=w*(float(pd==yd) if pd else .5);rankW+=w;nrank+=1
 return {'skill':1-err/base if base else None,'rank':rank/rankW if rankW else None,'finiteCoverage':fitW/tot if tot else None,
   'validCoverage':validW/tot if tot else None,'rankCoverage':rankW/tot if tot else None,'finitePairs':nfit,'rankPairs':nrank}
def range_of(Z,k):
 v=[z[k]for z in Z if z[k]is not None];return [min(v),max(v)]if v else None
def summarize(R):
 a=next((r for r in R if r['pred']),None)
 if not a:return {}
 O={}
 for k in a['pred']:
  s=metric(R,k)
  s['byModel']={m:metric([r for r in R if r['model']==m],k)for m in M}
  s['byStep']={str(j):metric([r for r in R if r['step']==j],k)for j in range(3)}
  if a['q'] is not None:s['byFormat']={str(q):metric([r for r in R if r['q']==q],k)for q in (11,24,53)}
  Z=[metric([r for r in R if r['model']!=m],k)for m in M]
  F=set(f for r in R for f in r['familyPair'])
  P=[metric([r for r in R if f not in r['familyPair']],k)for f in F]
  s['leaveModelOut']={t:range_of(Z,t)for t in ('skill','rank')}
  s['leavePedigreeOut']={t:range_of(P,t)for t in ('skill','rank')}
  O[k]=s
 return O

def natural_tradeoffs():
 # Per-model and pooled matched error ratios; never count format/state/step
 # repeats as independent models. Descriptive, no fitted ranking.
 pairs=[('TanYam7','Butcher7'),('TanYam7','TsitPap8-embedded'),('Golden6','Luther6'),('CV8','Curtis8'),('Tsitouras9','Sharp9')]
 out={}
 for a,b in pairs:
  ans={'order':S[a]['order'],'conventionalL2Ratio':score(a)['conventionalNorms/L2']/score(b)['conventionalNorms/L2'],'q':{}}
  for q in (11,24,53):
   d={}
   for m in M:
    X=[]
    for i in range(6):
     for j in range(3):
      U,V0=(O[m,i,j,k]for k in (a,b));R,W=(u['format'].get(str(q))for u in (U,V0))
      if R is None or W is None or any(R['bad'])or any(W['bad'])or U['intendedInvalidStages']or V0['intendedInvalidStages']:continue
      x=[U['truncation']/V0['truncation']]+[R[c]/W[c] if W[c]>0 else float('nan')for c in ('coefficient','arithmetic','oracleArithmetic','totalIncrement')]
      X.append(x)
    if X:d[m]=np.nanmedian(X,axis=0).tolist()
   z=np.array(list(d.values()));ans['q'][str(q)]={'modelMedians':d,'medianOfModelMedians':np.nanmedian(z,axis=0).tolist()if len(z)else None}
  out[a+'/'+b]=ans
 ans={}
 for k in NEW:
  U=[v for (m,i,j,u),v in O.items()if u==k]
  ans[k]={'order':S[k]['order'],'intendedTruncationRange':[min(v['truncation']for v in U),max(v['truncation']for v in U)],
   'intendedInvalidCount':sum(v['intendedInvalidStages']>0 for v in U),'format':{}}
  for q in (11,24,53):
   I=[v['format'].get(str(q))for v in U]
   X=[(u,v)for u,v in zip(U,I)if v is not None and not any(v['bad'])and not u['intendedInvalidStages']]
   ans[k]['format'][str(q)]={'valid':len(X),'invalid':len(U)-len(X),'coefficientVsTruncationMedian':float(np.median([v['coefficient']/u['truncation']for u,v in X]))if X else None,
    'arithmeticVsTruncationMedian':float(np.median([v['arithmetic']/u['truncation']for u,v in X]))if X else None}
 return out,ans

if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--prior',type=Path,required=True);a=ap.parse_args()
 D=json.load(open('design.json'))
 for n,d in D['priorHashes'].items():assert sha(a.prior/n)==d
 NEW=gzread('scores.json.gz');old=gzread(a.prior/'scores.json.gz')
 S={k:old[k]for k in D['priorComparatorOutputs']};assert not(set(S)&set(NEW));S.update(NEW)
 M=[m['id']for m in json.load(open(a.prior/'models.json'))];O={};V={};C={}
 for data,pp in ((gzread(a.prior/'observations.json.gz'),gzread(a.prior/'predictions.json.gz')),(gzread('observations.json.gz'),gzread('predictions.json.gz'))):
  for z in data:
   m=z['id']
   if m in C:assert C[m]==z['contexts'],(m,'context mismatch')
   C[m]=z['contexts']
   for v in z['observations']:
    k=v['method']
    if k not in S:continue
    ix=(m,v['state'],v['step'],k);assert ix not in O;O[ix]=v
  for z in pp:
   m=z['id']
   for i,r in enumerate(z['states']):
    for k,ds in r['predictions'].items():
     if k not in S:continue
     for j,v in enumerate(ds):
      ix=(m,i,j,k);assert ix not in V;V[ix]=v
 X={}
 for mode in ('priorOnly','newVsPrior','containsNew','newOnly','all'):
  X[mode]={}
  for p in range(6,10):
   ans={};meta={}
   for ch in ('truncation','coefficient','arithmetic','oracleArithmetic','storedArithmetic'):
    rows,info=collect(mode,p,ch);ans[ch]=summarize(rows);meta[ch]=info
    if mode in ('containsNew','newVsPrior')and ch in ('truncation','coefficient','oracleArithmetic')and rows:
     print(mode,p,ch,{k:(round(v['skill'],4)if v['skill']is not None else None,round(v['rank'],4)if v['rank']is not None else None,round(v['validCoverage'],4))for k,v in ans[ch].items()},flush=True)
   X[mode][str(p)]={'scores':ans,'counts':meta}
 P,R=natural_tradeoffs()
 Z={'comparison':X,'contrasts':P,'methodPrecision':R,
    'contrastColumns':['truncation','coefficient','arithmetic','oracleArithmetic','totalIncrement'],
    'exactRadicalStepMaxAbsBound':max(v['exactRadicalStepAbsMaxBound']for ix,v in O.items()if ix[3]in NEW),
    'unresolvedPredictions':sum(any(v.get(k) is None for k in ('principal','twoGrade'))for ix,v in V.items()if ix[3]in NEW),
    'scope':D['comparisonScope']}
 gzwrite('summary.json.gz',Z)
