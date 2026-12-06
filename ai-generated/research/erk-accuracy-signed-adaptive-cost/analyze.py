"""Evaluate prospectively frozen predictions, with explicit censoring and holdouts."""
import argparse,math,statistics,collections,itertools
from pathlib import Path
from gmpy2 import mpq as Q
import design as d
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--models',type=Path,required=True);a=p.parse_args()
M,S,D,H=d.inputs(a.repo,a.models);M={z['id']:z for z in M}
assert d.read(d.L/'design.json')==D and d.read(d.L/'input-hashes.json')==H
for v in (d.L/'PREDICTION-FREEZE.sha256').read_text().splitlines():
 sha,name=v.split();assert sha==d.digest(d.L/name)
P={z['id']:z['methods']for z in d.read(d.L/'predictions.json.gz')};PATH={z['id']:z['nodes']for z in d.read(d.L/'flow-paths.json.gz')}
O=d.read(d.L/'observations.json.gz');rows=[]
for z in O:
 mid=z['id'];m=M[mid]
 for x in z['rows']:
  k=x['method'];n=S[k]['usedStages'];p=S[k]['order'];e=x['normalizedToleranceExponent'];a=P[mid][k]
  x=dict(x,id=mid,domain=m['domain'],family=S[k]['family'],group=S[k]['group'],
       predictedRHS=a['predictedActualRHS'][str(e)]if a['resolved']else None,
       initialPredictedRHS=(3*n-1)*float(Q(m['horizon']))/0.9*2**e*(a['nodes'][0]['physicalRMS']/2**p)**(1/(p+1))if a['resolved']else None)
  assert x['rhsCalls']==x['acceptedRHSCalls']+x['rejectedRHSCalls']<=d.MAX_RHS
  assert len(x['acceptedTicks'])==x['counts']['accepted'] and sum(x['acceptedTicks'])==x['completedTicks']<=d.MESH_TICKS
  assert (3*n-2)*len(x['acceptedTicks'])<=x['acceptedRHSCalls']<=(3*n-1)*len(x['acceptedTicks'])
  assert (x['status']=='complete')==(x['completedTicks']==d.MESH_TICKS)
  if x['status']=='complete':
   r=PATH[mid][-1];rad=Q(r['radiusUpper']);y=tuple(map(Q,x['endpoint']));truth=tuple(map(Q,r['state']))+(Q(r['time']),)
   pd=m['dimension'];err2=sum((v-w)**2 for v,w in zip(y[:pd],truth[:pd]))/pd;lo,hi=map(Q,x['actualEndpointErrorBounds'])
   assert 0<=lo<=hi and hi>=rad and (hi-rad)**2>=err2 and (not lo or (lo+rad)**2<=err2)
   assert Q(x['clockError'])==y[-1]-truth[-1]
   if err2:assert abs(float(err2)/x['physicalEndpointErrorRMS']**2-1)<1e-14
  rows.append(x)
assert len(rows)==len(S)*len(M)*len(d.K) and len({(x['id'],x['method'],x['normalizedToleranceExponent'])for x in rows})==len(rows)
def ok(x):return x['status']=='complete'
def external(x):return x['group']in ('published-radical','exact-nearby')
def quant(v):
 z=sorted(v);n=len(z)
 if not n:return dict(n=0,min=None,p10=None,median=None,p90=None,max=None)
 def f(a):
  x=(n-1)*a;i=int(x);return z[i]+(x-i)*(z[min(n-1,i+1)]-z[i])
 return dict(n=n,min=z[0],p10=f(.1),median=f(.5),p90=f(.9),max=z[-1])
def reference_mid(a):return float((Q(a[0])+Q(a[1]))/2)
def score(x,k):
 m=S[x['method']];p=m['order'];s=3*m['usedStages']-1
 if k=='equal':return 1.
 if k=='stage':return s
 if k=='relative':return s*reference_mid(m['principalRelativeMaxBounds'])**(1/(p+1))
 if k=='conventional':return s*math.sqrt(reference_mid(m['principalConventionalL2SquaredBounds']))**(1/(p+1))
 if k=='signed-initial':return x['initialPredictedRHS']
 if k=='signed-path':return x['predictedRHS']
 raise ValueError(k)
def stats(z):
 candidates=[x for x in z if x['predictedRHS']is not None]
 G=collections.defaultdict(lambda:collections.defaultdict(list))
 for x in candidates:G[(x['domain'],x['id'])][x['order'],x['normalizedToleranceExponent']].append(x)
 W=[]
 for (domain,mid),blocks in G.items():
  local=[]
  for group,zz in blocks.items():
   p=[(x,y)for x,y in itertools.combinations(zz,2)if x['family']!=y['family']and ok(x)and ok(y)]
   if p:local.append(p)
  if local:W.append(local)
 names=('equal','stage','relative','conventional','signed-initial','signed-path');out={}
 for k in names:
  E=D=C=0.;N=0;abslog=[]
  for blocks in W:
   for z0 in blocks:
    w=1/(len(W)*len(blocks)*len(z0))
    for x,y in z0:
     a=math.log(x['rhsCalls']/y['rhsCalls']);b=math.log(score(x,k)/score(y,k))
     D+=w*a*a;E+=w*(a-b)**2;N+=1;C+=w*(1 if a*b>0 else .5 if a==0 or b==0 else 0)
     abslog.append(abs(a-b)/math.log(2))
  out[k]=dict(pairRatioSkill=1-E/D if D else None,pairConcordance=C if N else None,
              medianAbsLog2RatioDiscrepancy=statistics.median(abslog)if abslog else None,comparisons=N)
 A=[x for x in candidates if ok(x)]
 rat=[x['rhsCalls']/x['predictedRHS']for x in A];initial=[x['rhsCalls']/x['initialPredictedRHS']for x in A];acc=[x['acceptedRHSCalls']/x['predictedRHS']for x in A]
 return dict(planned=len(z),complete=sum(map(ok,z)),resolvedComplete=len(A),domainModelsWithComparisons=len(W),
     pairStats=out,actualOverPredicted=quant(rat),acceptedOverPredicted=quant(acc),
     actualOverInitialPrediction=quant(initial),initialMedianAbsLog2Cost=statistics.median(abs(math.log2(r))for r in initial)if initial else None,
     geometricMeanActualOverPredicted=math.exp(statistics.mean(map(math.log,rat)))if rat else None,
     medianAbsoluteLog2Cost=statistics.median(abs(math.log2(r))for r in rat)if rat else None,
     withinFactor1p1=sum(1/1.1<=r<=1.1 for r in rat),withinFactor1p25=sum(1/1.25<=r<=1.25 for r in rat),
     budgetClassification=dict(collections.Counter(('predWithin'if x['predictedRHS']<=d.MAX_RHS else'predAbove')+('-complete'if ok(x)else'-failed')for x in candidates)))
F={}
for sel in ('all','external'):
 z=[x for x in rows if sel=='all'or external(x)]
 F[sel]=stats(z)
 for e in d.K:
  rr=[x for x in z if x['normalizedToleranceExponent']==e]
  F[f'{sel}-{e}']=stats(rr)
  for m in M:
   F[f'{sel}-{e}-omit-{m}']=stats([x for x in rr if x['id']!=m])
 for p in sorted(set(x['order']for x in z)):F[f'{sel}-p{p}']=stats([x for x in z if x['order']==p])
# Sensitivity only (no training or fitted coefficients): omit entire
# independently named construction families at the finest tolerance.
for omit in sorted(set(x['family']for x in rows if external(x))):
 F['external-9-omit-family-'+omit]=stats([x for x in rows if external(x)and x['normalizedToleranceExponent']==max(d.K)and x['family']!=omit])
for k in M:F[k]=stats([x for x in rows if x['id']==k])
V=collections.defaultdict(list)
for x in rows:V[x['id'],x['method']].append(x)
scaling={}
for k1,k2 in zip(d.K,d.K[1:]):
 A=[];B=[];C=[];N=0
 for z in V.values():
  D0={x['normalizedToleranceExponent']:x for x in z};a,b=D0[k1],D0[k2]
  if ok(a)and ok(b):
   N+=1;A.append(b['rhsCalls']/a['rhsCalls']/2**(k2-k1));B.append(b['counts']['accepted']/a['counts']['accepted']/2**(k2-k1))
   if a['physicalEndpointErrorRMS']and b['physicalEndpointErrorRMS']:
    C.append(b['physicalEndpointErrorRMS']/a['physicalEndpointErrorRMS']*2**(a['order']*(k2-k1)))
 scaling[f'{k1}-{k2}']={'completePairs':N,'actualWorkRatioOverAsymptotic':quant(A),'acceptedCountRatioOverAsymptotic':quant(B),
                      'endpointErrorRatioOverAsymptotic':quant(C)}
checks=[c for z in O for c in z['precisionChecks']]
formal=d.read(d.L/'formal-validation.json')
C={'planned':len(rows),'statusCounts':dict(collections.Counter(x['status']for x in rows)),
   'actualRHSCalls':sum(x['rhsCalls']for x in rows),'acceptedRHSCalls':sum(x['acceptedRHSCalls']for x in rows),
   'rejectedRHSCalls':sum(x['rejectedRHSCalls']for x in rows),'guardFailureRHSCalls':sum(x['guardFailureRHSCalls']for x in rows),
   'acceptedMacroSteps':sum(x['counts']['accepted']for x in rows),'rejectedEstimate':sum(x['counts']['rejectedEstimate']for x in rows),
   'rejectedGuard':sum(x['counts']['rejectedGuard']for x in rows),'rejectedGuardCauses':dict(collections.Counter(v for x in rows for v,n in x['failureCounts'].items()for _ in range(n))),
   'maxInitialRoundoff':max(x['maxInitialRoundingDifference']for x in rows),'tinyTapMargins':sum(x['marginChecks']for x in rows)+sum(x['marginChecks']for x in checks),
   'tinyTapMinimumMarginLog2':min(x['minMarginLog2']for x in (*rows,*checks)if x['minMarginLog2']is not None),
   'precisionCheckCount':len(checks),'maxPrecisionReplayDifference':max(x['maxDifference']for x in checks),
   'maxPrecisionReplayDifferenceRatioToActualError':max(x['ratioToActualError']for x in checks),
   'principalNodes':sum(v['potentialPrincipalNodeCount']for v in formal),'resolvedPrincipalNodes':sum(v['nonzeroPrincipalNodeCount']for v in formal),
   'maxLowerGradeResidualUpper':max(v['maxLowerGradeResidualUpper']for v in formal),
   'clockFormalChecks':sum(v['clockCoefficientChecks']for v in formal),
   'independentFormalPolyChecks':sum(len(v['formalChecks'])for v in formal),
   'exactRationalFormalChecks':sum('exactRational'in c for v in formal for c in v['formalChecks']),
   'maxSimpson32vs64RelDiff':max(x['simpsonRefinementRelativeDifference']for v in P.values()for x in v.values()if x['resolved']),
   'maxPointwiseRMSRelativeWidth':max(y['rmsRelativeWidth']for v in P.values()for x in v.values()for y in x['nodes']if y['rmsRelativeWidth']is not None)}
d.wr(d.L/'summary.json.gz',{'counts':C,'stats':F,'scaling':scaling})
print('COUNTS',C)
for k in ('all','external','all-5','all-7','all-9','external-5','external-7','external-9'):
 x=F[k]
 print(k,x['complete'],x['actualOverPredicted'],[(s,round(v['pairRatioSkill'],5)if v['pairRatioSkill']is not None else None,round(v['pairConcordance'],5)if v['pairConcordance']is not None else None,v['comparisons'])for s,v in x['pairStats'].items()])
print('SCALING',scaling)
print('SUMMARY',d.digest(d.L/'summary.json.gz'))
