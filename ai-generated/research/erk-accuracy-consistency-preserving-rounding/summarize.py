"""Family/model-balanced paired error summaries; no new method quality score."""
import json,gzip,math
from pathlib import Path
from statistics import median
from collections import Counter,defaultdict
from scalar_profile import Q
def read(f):return json.load(gzip.open(f,'rt'))
B=read('balanced-weights.json.gz');G=read('balanced-grade-profiles.json.gz');F=read('observations.json.gz')
D=json.load(open('empirical-design.json'));B={k:z for k,z in B.items()if not z.get('literalAliasOf')}
def family(k):
 f=B[k]['family'];return {'Verner classical pairs':'Verner','Verner 78':'Verner','Verner 65':'Verner'}.get(f,f)
def named(k):return B[k]['group'] not in ('extrapolation','internal-exact')
def ratio(a,b):
 if not a:return 1. if not b else float('inf')
 return b/a
def quant(z,p):
 v=sorted(z);T=sum(w for x,w in v);s=0.
 for x,w in v:
  s+=w
  if s>=p*T:return x if math.isfinite(x)else None
 return v[-1][0]if math.isfinite(v[-1][0])else None
C=[]
for m in F:
 for z in m['rows']:
  C.append(dict(z,model=m['id']))
CHANNELS=sorted({k for v in C for k in v['channels']})
def metric(rows,c):
 H=defaultdict(lambda:defaultdict(lambda:defaultdict(list)))
 for z in rows:
  if c in z['channels']:
   k=z['method'];H[family(k)][k][z['model']].append(z['channels'][c])
 if not H:return None
 out=[];rates=Counter();n=0
 for fam,M in H.items():
  for m,Z in M.items():
   for d,L in Z.items():
    w=1/len(H)/len(M)/len(Z)/len(L)
    for x,y in L:
     r=ratio(x,y);out.append((r,w));n+=1
     rates['strictBetter']+=w*(y<x)
     rates['strictWorse']+=w*(y>x)
     rates['nearTie']+=w*(r>=1-1e-12 and r<=1+1e-12)
     rates['materialBetter']+=w*(r<.99)
     rates['materialWorse']+=w*(r>1.01)
     rates['zeroOldPositiveNew']+=w*(x==0 and y>0)
     rates['zeroBoth']+=w*(x==0 and y==0)
     rates['exactTie']+=w*(x==y)
 return {'validCells':n,'plannedCells':len(rows),'familyCount':len(H),
         'methods':sum(map(len,H.values())),'models':len({z['model']for z in rows}),
         'newOverOld10_50_90':[quant(out,p)for p in (.1,.5,.9)],
         **{k:float(v)for k,v in rates.items()}}
def panel(rows):
 return {k:r for k in CHANNELS if(r:=metric(rows,k))is not None}
summary={'literalMethods':len(B),'exactRounding':{},'gradeRepair':{},
 'frozenEmpiricalVariants':sum(map(len,D['methodFormats'].values())),'empiricalMethods':len(D['methodFormats']),
 'plannedCells':90*sum(map(len,D['methodFormats'].values())),'observedCells':len(C),'missingRecords':sum(len(z['missing'])for z in F),
 'verifiedHighPrecisionChecks':sum(len(z['checks'])for z in F),
 'maxHighPrecisionReplayDifference':max(z['precisionReplayDifference']for m in F for z in m['checks']),
 'min17IsolatedIntervalChecks':sum('isolatedTapExactIncrementBound'in z for z in C),
 'maxMin17IsolatedBound':max(z['isolatedTapExactIncrementBound']for z in C if 'isolatedTapExactIncrementBound'in z),
 'channels':{},'methods':{},'leaveOut':{}}
for q in (11,24,53):
 V=[z['formats'][str(q)]for z in B.values()];I=[z for z in V if Q(z['nearestConsistencyResidual'])];Y=[z for z in I if z['extended']['feasible']]
 u=[float(Q(z['extended']['minimaxCostBounds'][1]))for z in Y]
 summary['exactRounding'][str(q)]={'inconsistentNearest':len(I),'adjacentFeasibleRepairs':sum(z['feasible']for z in I),
       'globalMinmaxRepairs':len(Y),'allBracketsComplete':all(z['bracketComplete']for z in V),
       'noSolutionWithin64u':[k for k,z in B.items()if not z['formats'][str(q)]['extended']['feasible']],
       'minimaxNormalizedCostMedian':median(u),'maxMinimaxNormalizedCost':max(u),'within2u':sum(v<=2 for v in u),
       'flipCounts':dict(Counter(str(z['extended']['flips'])for z in Y)),
       'maxCostIntervalWidth':max(float(Q(z['extended']['minimaxCostBounds'][1])-Q(z['extended']['minimaxCostBounds'][0]))for z in Y),
       'smallExhaustiveChecks':sum(z['exhaustiveCrosscheck']for z in V)}
 Z=[z[str(q)]for z in G.values()if str(q)in z];r=[];w=b=0
 for x in Z:
  u,v=map(Q,x['newMaxRelativeThroughP']);s,t=map(Q,x['oldMaxRelativeThroughP']);assert s>0
  r.append(float((u+v)/(s+t)));b+=v<s;w+=u>t
 summary['gradeRepair'][str(q)]={'repaired':len(Z),'leadingGrades':dict(Counter(str(z['firstDefiniteGrade'])for z in Z)),
    'allGradeMaxMedianRatio':median(r),'allGradeMaxStrictlyBetter':b,'allGradeMaxStrictlyWorse':w,'maxRatio':max(r),'minRatio':min(r)}
 for mode in ('all','named'):
  Qc=[z for z in C if z['bits']==q and(mode=='all'or named(z['method']))]
  for p in ('all',*sorted({B[z['method']]['order']for z in Qc})):
   L=[z for z in Qc if p=='all'or B[z['method']]['order']==p]
   summary['channels']['/'.join(map(str,(q,mode,p)))]=panel(L)
   if p=='all':
    for j in (0,1,2):summary['channels']['/'.join(map(str,(q,mode,'step',j)))]=panel([z for z in L if z['step']==j])
 for k in sorted({z['method']for z in C if z['bits']==q}):
  summary['methods'][k+'/'+str(q)]=panel([z for z in C if z['method']==k and z['bits']==q])
# Whole construction-family/model exclusions for the main binary64-sized
# format, not a stochastic independence claim.
L=[z for z in C if z['bits']==53]
for c in ('coefficient','arithmetic','combinedRoundingAtStoredInput','totalIncrement','storedTotal'):
 for mode in ('all','named'):
  Z=[z for z in L if mode=='all'or named(z['method'])]
  for axis,keys,test in [('family',set(family(z['method'])for z in Z),lambda z,k:family(z['method'])!=k),
                        ('model',set(z['model']for z in Z),lambda z,k:z['model']!=k)]:
   r=[metric([z for z in Z if test(z,k)],c)for k in keys]
   def rang(f):
    v=[f(x)for x in r if x is not None and f(x)is not None];return [min(v),max(v)]if v else None
   summary['leaveOut']['/'.join((c,mode,axis))]={'medianRatio':rang(lambda x:x['newOverOld10_50_90'][1]),'strictBetter':rang(lambda x:x['strictBetter']),
       'materialBetter':rang(lambda x:x['materialBetter'])}
with gzip.GzipFile('summary.json.gz','wb',mtime=0) as f:
 f.write((json.dumps(summary,sort_keys=True,indent=1,allow_nan=False)+'\n').encode())
for q in (11,24,53):
 print(q,summary['exactRounding'][str(q)],summary['gradeRepair'][str(q)])
 for mode in ('all','named'):
  print(q,mode,{k:(v['newOverOld10_50_90'],round(v['strictBetter'],4),round(v['materialBetter'],4),v['validCells'])for k,v in summary['channels'][f'{q}/{mode}/all'].items()})
print('checks',summary['verifiedHighPrecisionChecks'],summary['maxHighPrecisionReplayDifference'],summary['min17IsolatedIntervalChecks'],summary['maxMin17IsolatedBound'])
