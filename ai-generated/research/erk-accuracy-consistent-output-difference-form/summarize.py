"""Pairwise family-balanced summaries, including correct conditional output."""
import json,gzip,math
from pathlib import Path
from collections import Counter,defaultdict
from statistics import median
from scalar_profile import Q

def read(p):return json.load(gzip.open(p,'rt'))
A=read('algebraic-profile.json.gz');F=read('observations.json.gz');D=json.load(open('design.json'))
C=[dict(z,model=m['id'])for m in F for z in m['rows']]
def fam(k):
 f=A[k]['family'];return {'Verner classical pairs':'Verner','Verner 78':'Verner','Verner 65':'Verner'}.get(f,f)
def named(k):return A[k]['group']not in ('extrapolation','internal-exact')
def inconsistent(z):return Q(A[z['method']]['formats'][str(z['bits'])]['nearestConsistencyResidual'])!=0
def weights(rows):
 H=defaultdict(lambda:defaultdict(lambda:defaultdict(list)))
 for z in rows:H[fam(z['method'])][z['method']][z['model']].append(z)
 for f,M in H.items():
  for k,Z in M.items():
   for mid,L in Z.items():
    w=1/len(H)/len(M)/len(Z)/len(L)
    for z in L:yield z,w
def ratio(a,b):return b/a if a else (1. if not b else float('inf'))
def quant(L,p):
 if not L:return None
 v=sorted(L);s=0.;t=sum(w for x,w in v)
 for x,w in v:
  s+=w
  if s>=p*t:return x if math.isfinite(x)else None
 return v[-1][0]if math.isfinite(v[-1][0])else None
def summary_pairs(rows,c,base,new):
 R=[z for z in rows if c in z['channels']and all(v in z['channels'][c]for v in (base,new))]
 if not R:return None
 L=[];rates=Counter()
 for z,w in weights(R):
  x,y=(z['channels'][c][v]for v in (base,new));r=ratio(x,y);L.append((r,w))
  rates['strictBetter']+=w*(y<x);rates['strictWorse']+=w*(y>x);rates['exactTie']+=w*(x==y)
  rates['materialBetter']+=w*(r<.99);rates['materialWorse']+=w*(r>1.01)
  rates['zeroBoth']+=w*(x==0 and y==0);rates['zeroBasePositiveNew']+=w*(x==0 and y>0)
  rates['positiveBaseZeroNew']+=w*(x>0 and y==0)
 return {'validCells':len(R),'familyCount':len({fam(z['method'])for z in R}),
  'methodCount':len({z['method']for z in R}),'modelCount':len({z['model']for z in R}),
  'newOverBase10_50_90':[quant(L,p)for p in (.1,.5,.9)],**dict(rates)}
def conditional(rows,base,new):
 R=[z for z in rows if 'componentCounts'in z and all(v in z['componentCounts']for v in (base,new))]
 if not R:return None
 out={k:0. for k in ('baseCorrectComponentFraction','newCorrectComponentFraction','baseAllComponentsCorrect','newAllComponentsCorrect',
                    'exactDifferenceFraction','sterbenzCertifiedFraction','zeroPreFinalCorrectionError')}
 p=[];scale=[]
 for z,w in weights(R):
  a,b=z['componentCounts'][base],z['componentCounts'][new]
  out['baseCorrectComponentFraction']+=w*a[0]/a[1];out['newCorrectComponentFraction']+=w*b[0]/b[1]
  out['baseAllComponentsCorrect']+=w*(a[0]==a[1]);out['newAllComponentsCorrect']+=w*(b[0]==b[1])
  x,y,n=z['differenceCounts'];out['exactDifferenceFraction']+=w*(x/n if n else 1.)
  out['sterbenzCertifiedFraction']+=w*(y/n if n else 1.)
  out['zeroPreFinalCorrectionError']+=w*(z['preFinalCorrectionError']==0)
  p.append((ratio(z['channels']['outputFormation'][base],z['preFinalCorrectionError']),w))
  scale.append((ratio(z['channels']['absoluteTermScale']['direct'],z['channels']['absoluteTermScale']['centered']),w))
 out['preFinalCenteredOverBaseOutputError10_50_90']=[quant(p,x)for x in (.1,.5,.9)]
 out['centeredOverDirectTermScale10_50_90']=[quant(scale,x)for x in (.1,.5,.9)]
 return {'validCells':len(R),**out}
MODE={'all':lambda z:True,'inconsistent':inconsistent,'consistent':lambda z:not inconsistent(z),
      'named':lambda z:named(z['method']),'named-inconsistent':lambda z:named(z['method'])and inconsistent(z)}
CH=sorted({k for z in C for k in z['channels']})
PAIRS=[('direct','centered'),('balanced','centered'),('direct','balanced')]
# Compare balanced with centered/direct on the inconsistent matched subset;
# consistent RNE=b_balanced would otherwise add many trivial ties.
S={'catalogLiteralCount':len(A),'plannedCells':len(A)*5*6*3*3,'observedCells':len(C),
 'missingRecords':sum(len(z['missing'])for z in F),
 'archiveBaselineChecks':sum(z['archivedBaselineChecks']for z in F),
 'archiveBalancedChecks':sum(z['archivedBalancedChecks']for z in F),
 'highPrecisionRechecks':sum(len(z['checks'])for z in F),
 'maxHighPrecisionReplayDifference':max(z['precisionReplayDifference']for m in F for z in m['checks']),
 'min17IsolatedIntervalChecks':sum('isolatedTapExactIncrementBound'in z for z in C),
 'maxMin17IsolatedBound':max(z['isolatedTapExactIncrementBound']for z in C if 'isolatedTapExactIncrementBound'in z),
 'algebraic':{},'panels':{},'methodPanels':{},'leaveOut':{}}
for q in (11,24,53):
 q0=str(q);Z=[z for z in C if z['bits']==q];z0=[z['formats'][q0]for z in A.values()]
 Aout={}
 for mode,v in [('all',z0),('inconsistent',[z for z in z0 if Q(z['nearestConsistencyResidual'])])]:
  k=[float(Q(z['normalizedRelativeCostBounds'][1]))for z in v if z['normalizedRelativeCostBounds']is not None]
  Aout[mode]={'tables':len(v),'leadingDefectiveGrade':dict(Counter(str(z['leadingDefectiveGradeThroughOrder'])for z in v)),
     'implicitAnchorNotRepresentable':sum(not z['implicitAnchorRepresentable']for z in v),
     'addsNonzeroAtExactZeroAnchor':sum(z['addsNonzeroAtExactZeroAnchor']for z in v),
     'normalizedCostMedian':median(k),'normalizedCostMax':max(k),
     'additionalOutputPrimitiveOperationsMedian':median(3*z['correctionNonzeroWeights']+2-(2*z['nearestNonzeroWeights']+1)for z in v)}
 S['algebraic'][q0]=Aout
 for mode,mfun in MODE.items():
  L=[z for z in Z if mfun(z)]
  for part,W in [('all',L)]+[(f'step{j}',[z for z in L if z['step']==j])for j in range(3)]+[(f'order{p}',[z for z in L if A[z['method']]['order']==p])for p in sorted({A[z['method']]['order']for z in L})]:
   for b,n in PAIRS:
    if (b=='balanced'or n=='balanced')and mode not in ('inconsistent','named-inconsistent'):continue
    P={c:r for c in CH if(r:=summary_pairs(W,c,b,n))is not None}
    if P:
     k='/'.join((q0,mode,part,b,n));S['panels'][k]={'channels':P,'conditional':conditional(W,b,n)}
 for k in sorted({z['method']for z in Z}):
  W=[z for z in Z if z['method']==k]
  P={c:r for c in CH if(r:=summary_pairs(W,c,'direct','centered'))is not None}
  S['methodPanels'][k+'/'+q0]={'channels':P,'conditional':conditional(W,'direct','centered')}
 if q!=53:continue
 for mode in ('all','inconsistent','named-inconsistent'):
  L=[z for z in Z if MODE[mode](z)]
  for b,n in PAIRS[:2]:
   if b=='balanced'and mode=='all':continue
   for c in ('coefficient','outputFormation','arithmetic','combinedRoundingAtStoredInput','totalIncrement','storedTotal'):
    for axis,keys,keep in [('family',{fam(z['method'])for z in L},lambda z,k:fam(z['method'])!=k),
                          ('model',{z['model']for z in L},lambda z,k:z['model']!=k)]:
     rr=[summary_pairs([z for z in L if keep(z,k)],c,b,n)for k in keys];rr=[r for r in rr if r is not None]
     def rg(f):
      v=[f(x)for x in rr if f(x)is not None];return [min(v),max(v)]if v else None
     S['leaveOut']['/'.join((mode,b,n,c,axis))]={'medianRatio':rg(lambda x:x['newOverBase10_50_90'][1]),
          'strictBetter':rg(lambda x:x['strictBetter']),'materialBetter':rg(lambda x:x['materialBetter'])}
with gzip.GzipFile('summary.json.gz','wb',mtime=0)as f:f.write((json.dumps(S,sort_keys=True,indent=1,allow_nan=False)+'\n').encode())
print({k:v for k,v in S.items()if isinstance(v,(int,float))})
for q in (11,24,53):
 print(q,S['algebraic'][str(q)])
 for mode in ('all','inconsistent','consistent','named-inconsistent'):
  for b,n in PAIRS[:2]:
   k='/'.join(map(str,(q,mode,'all',b,n)));P=S['panels'].get(k)
   if P is None:continue
   print(q,mode,b,n,{k:(v['newOverBase10_50_90'][1],round(v['strictBetter'],4),round(v['materialBetter'],4),round(v['materialWorse'],4),v['validCells'])for k,v in P['channels'].items()})
   print('conditional',P['conditional'])
