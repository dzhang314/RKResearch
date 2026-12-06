"""No-fit adaptive work ratios, certified endpoint frontier, and estimator controls."""
import argparse,json,math,itertools,collections,statistics
from pathlib import Path
from gmpy2 import mpq as Q
import design as d
P=argparse.ArgumentParser();P.add_argument('--repo',type=Path,required=True);a=P.parse_args()
M,S,D,H=d.inputs(a.repo);models={m['id']:m for m in M}
assert d.read(d.L/'design.json')==D
data=d.read(d.L/'observations.json.gz');raw=[]
for z in data:
 for x in z['rows']:raw.append(dict(x,id=z['id'],domain=models[z['id']]['domain'],order=S[x['method']]['order'],family=S[x['method']]['family'],group=S[x['method']]['group']))
assert len(raw)==len(M)*len(S)*sum(map(len,d.TOLS.values()))
assert len({(x['id'],x['method'],x['bits'],x['toleranceExponent'])for x in raw})==len(raw)
def ok(x):return x['status']=='complete'
def quant(x):
 z=sorted(x);v=len(z)
 if not v:return {'n':0,'min':None,'p10':None,'median':None,'p90':None,'max':None}
 def at(k):
  t=(v-1)*k;j=int(t);return z[j]+(t-j)*(z[min(v-1,j+1)]-z[j])
 return dict(n=v,min=z[0],p10=at(.1),median=at(.5),p90=at(.9),max=z[-1])
def gm(x):return math.exp(statistics.mean(map(math.log,x)))if x else None
def mids(k):
 x=S[k]
 def mid(v):return float((Q(v[0])+Q(v[1]))/2)
 z={'stage':3*x['usedStages']-1,'relative':mid(x['principalRelativeMaxBounds']),
    'conventional':math.sqrt(mid(x['principalConventionalL2SquaredBounds']))}
 return z
def predict(k,name,affine=False):
 z=S[k];s=3*z['usedStages']-1;p=z['order'];m=mids(k)
 if name=='equal':return 1.
 if name=='stage':return s
 if name in ('relative','conventional'):return s*m[name]**(1/(p+1))
 if name=='chain':
  if z['firstLinearRelativeBounds'] is None:return None
  n=z['linearOrder']+1
  # Grade of first chain failure, which need not equal general p+1.
  # Comparison below is *within the same linear failure grade*, and only
  # on the autonomous affine model. Actual controller still uses p.
  j=float((Q(z['firstLinearRelativeBounds'][0])+Q(z['firstLinearRelativeBounds'][1]))/2)
  return s*(j/math.factorial(n))**(1/n)
 raise ValueError(name)
def within_pairs(rows,affine=False):
 B=collections.defaultdict(list)
 for x in rows:B[x['domain'],x['id'],x['order'],x['bits'],x['toleranceExponent']].append(x)
 G={}
 for key,block in B.items():
  pairs=[]
  for u,v in itertools.combinations(block,2):
   if u['family']==v['family'] or not(ok(u)and ok(v)):continue
   if affine and S[u['method']]['linearOrder']!=S[v['method']]['linearOrder']:continue
   pairs.append((u,v))
  if pairs:G[key]=pairs
 return G
def cost_skill(rows,names,affine=False):
 G=within_pairs(rows,affine);A=collections.defaultdict(lambda:collections.defaultdict(lambda:collections.defaultdict(lambda:collections.defaultdict(list))))
 # Domain / ODE / tolerance-format / same-order block all balanced.
 # No independence claim for the resulting pairs.
 for (dom,mid,p,q,t),pairs in G.items():
  A[dom][mid][q,t][p]=pairs
 out={}
 for name in names:
  num=den=rank=weight=0.;count=0;rat=[]
  for dom,md in A.items():
   for mid,bt in md.items():
    for qt,pd in bt.items():
     for p,B in pd.items():
      w=1/(len(A)*len(md)*len(bt)*len(pd)*len(B))
      for u,v in B:
       x,y=predict(u['method'],name,affine),predict(v['method'],name,affine)
       if x is None or y is None:continue
       r=math.log(u['rhsCalls']/v['rhsCalls']);z=math.log(x/y)
       den+=w*r*r;num+=w*(r-z)**2;count+=1;weight+=w
       rank+=w*(1. if r*z>0 else .5 if r==0 or z==0 else 0.)
       rat.append(abs(r-z)/math.log(2))
  out[name]={'pairRatioR2Like':1-num/den if den else None,'weightedPairConcordance':rank/weight if weight else None,
             'comparisonCount':count,'weightCoverage':weight,'medianAbsLog2RatioDiscrepancy':statistics.median(rat)if rat else None}
 return dict(availableBlocks=len(G),domainCount=len(A),modelCount=len({k[1]for k in G}),scores=out)
names=('equal','stage','relative','conventional')
skills={}
for q in map(int,d.TOLS):
 for ext in (False,True):
  z=[x for x in raw if x['bits']==q and x['order']>=9 and (not ext or x['group'] in ('published-radical','exact-nearby'))]
  label=f'{q}-'+('external'if ext else'all')
  skills[label]=cost_skill(z,names)
  for ex in d.TOLS[str(q)]:
   skills[label+f'-tol{ex}']=cost_skill([x for x in z if x['toleranceExponent']==ex],names)
  for omit in sorted(set(x['domain']for x in z)):
   skills[label+'-omit-'+omit]=cost_skill([x for x in z if x['domain']!=omit],names)
for q in map(int,d.TOLS):
 z=[x for x in raw if x['bits']==q and x['id']=='ou-second-moment' and x['order']>=9]
 skills[f'{q}-affine-same-linear-grade']=cost_skill(z,(*names,'chain'),True)
 z=[x for x in raw if x['bits']==q and x['order']>=9 and x['id']!='ou-second-moment']
 skills[f'{q}-nonautonomous-or-nonlinear']=cost_skill(z,names)

totals={'planned':len(raw),'statuses':dict(collections.Counter(x['status']for x in raw)),
        'actualRHSCalls':sum(x['rhsCalls']for x in raw),'acceptedRHSCalls':sum(x['acceptedRHSCalls']for x in raw),
        'rejectedRHSCalls':sum(x['rejectedRHSCalls']for x in raw),'guardFailureRHSCalls':sum(x['guardFailureRHSCalls']for x in raw),
        'acceptedMacroSteps':sum(len(x['acceptedTicks'])for x in raw),'attempts':sum(x['counters']['attempts']for x in raw),
        'completeTelescoping':sum(x.get('telescopingExact',False)for x in raw),
        'mapCheckCount':sum(len(z['independentMapChecks'])for z in data),
        'mapCheckFailures':sum('failure'in x for z in data for x in z['independentMapChecks']),
        'maxIndependentMapDifference':max(x.get('maxDifference',0.)for z in data for x in z['independentMapChecks']),
        'tapMarginChecks':sum(z['margin']['checks']for z in data),
        'minimumLog2TapMargin':min(z['margin']['minLog2SafetyMargin']for z in data if z['margin']['minLog2SafetyMargin']is not None),
        'controllerExactFallbacks':sum(x['counters']['fallback']for x in raw),
        'acceptedPhysicalStagnation':sum(x['counters']['acceptedStagnantPhysical']for x in raw),
        'negativeParticleAccepted':sum(x['counters']['acceptedNegativeParticleState']for x in raw)}
def endpoint_interval(x):return tuple(map(Q,x['endpointTruthRMSBounds']))
def frontier(z):
 z=[x for x in z if ok(x)];I=[endpoint_interval(x)for x in z];J=[]
 for i,v in enumerate(z):
  if not any(j!=i and u['rhsCalls']<=v['rhsCalls'] and I[j][1]<=I[i][0] and
     (u['rhsCalls']<v['rhsCalls'] or I[j][1]<I[i][0]) for j,u in enumerate(z)):
   J.append(v)
 return J
def compact(x):return {k:x[k]for k in ('method','family','order','bits','toleranceExponent','rhsCalls','endpointTruthRMSBounds','errors','status')if k in x}
pareto=[];targets=[];winner_count={};qual_count={}
for q in map(int,d.TOLS):
 A=collections.Counter();B=collections.Counter()
 for m in M:
  mid=m['id'];z=[x for x in raw if x['id']==mid and x['bits']==q and ok(x)]
  live=frontier(z)
  pareto.append({'bits':q,'id':mid,'nComplete':len(z),'frontier':[compact(x)for x in live]})
  for ex in d.TOLS[str(q)]:
   e=Q(2)**(-ex);v=[x for x in z if endpoint_interval(x)[1]<=e]
   n=min((x['rhsCalls']for x in v),default=None)
   best=[x for x in v if x['rhsCalls']==n];n2=min((x['rhsCalls']for x in v if x['order']>=9),default=None)
   high=[x for x in v if x['order']>=9 and x['rhsCalls']==n2]
   B[str(ex)]+=bool(best)
   for k in set(x['method']for x in best):A[k]+=1/len(set(x['method']for x in best))
   def subgroup(p):
    t=[x for x in v if x['order']==p];nr=min((x['rhsCalls']for x in t),default=None)
    return [compact(x)for x in t if x['rhsCalls']==nr]
   targets.append({'bits':q,'id':mid,'endpointTargetExponent':ex,'qualifiedCount':len(v),'best':[compact(x)for x in best],
                   'bestOrderAtLeast9':[compact(x)for x in high],'bestOrder11':subgroup(11),'bestOrder12':subgroup(12)})
 winner_count[str(q)]=dict(A);qual_count[str(q)]=dict(B)
# Effectivity and local tolerance false-accept tests on independently known analytic flow.
by_local={}
for q in map(int,d.TOLS):
 for ex in d.TOLS[str(q)]:
  for band in ('all','high'):
   z=[x for x in raw if x['analyticLocalControl']and x['bits']==q and x['toleranceExponent']==ex and
      (band=='all'or x['order']>=9)]
   C=collections.Counter()
   for x in z:C.update(x['counters'])
   A=[x for x in z if x['counters']['accepted']]
   k='acceptedTrueLocalExceeds'
   by_local[f'{q}-{ex}-{band}']={'runs':len(z),'complete':sum(map(ok,z)),'runsWithAccepted':len(A),'acceptedSteps':C['accepted'],
       'trueExceeds':C[k],'trueAmbiguous':C['acceptedTrueLocalAmbiguous'],'falseAcceptSharePerTrajectory':quant([x['counters'][k]/x['counters']['accepted']for x in A]),
       'rawFalseAcceptShare':C[k]/C['accepted']if C['accepted']else None,
       'runsAnyExceeds':sum(bool(x['counters'][k])for x in A),'acceptedZeroEstimate':C['acceptedZeroEstimate'],
       'acceptedTrueLocalPositiveEstimateZero':C['acceptedTrueLocalPositiveEstimateZero'],
       'acceptedStateZeroIncrementNonzero':C['acceptedStateZeroIncrementNonzero'],
       'acceptedIncrementZeroStateNonzero':C['acceptedIncrementZeroStateNonzero'],
       'medianRunEffectivity':quant([x['estimatorEffectivity']['median']for x in A if x['estimatorEffectivity']['median']is not None]),
       'maxTrueLocalErrorOverTol':max((x['actualLocalErrorOverTol']['max']for x in A),default=None)}
# Strictly tighter local tolerance leading to provably worse actual endpoint error.
monotonic={};floor={}
for q in map(int,d.TOLS):
 C=collections.Counter();rat=[];A=collections.defaultdict(list)
 for x in raw:
  if x['bits']==q:A[x['id'],x['method']].append(x)
 for md,z in A.items():
  z.sort(key=lambda x:x['toleranceExponent'])
  for u,v in zip(z,z[1:]):
   C['adjacentPlanned']+=1
   if ok(u)and not ok(v):C['completeToIncomplete']+=1
   if not(ok(u)and ok(v)):continue
   C['completeAdjacent']+=1;C['costIncrease']+=v['rhsCalls']>u['rhsCalls']
   L,U=endpoint_interval(u);l,h=endpoint_interval(v)
   if U<l:
    C['definiteErrorIncrease']+=1
    if v['rhsCalls']>u['rhsCalls']:C['worseMoreWork']+=1
   elif h<L:C['definiteErrorDecrease']+=1
   else:C['intervalOverlap']+=1
   if 'truncation'in u.get('errors',{}) and 'truncation'in v.get('errors',{}):
    C['bothProxy']+=1;C['proxyTruncationDecrease']+=v['errors']['truncation']<u['errors']['truncation']
   if u['errors']['total'] and v['errors']['total']:rat.append(v['errors']['total']/u['errors']['total'])
 monotonic[str(q)]=dict(C,endpointErrorRatio=quant(rat))
 for ex in d.TOLS[str(q)]:
  z=[x for x in raw if x['bits']==q and x['toleranceExponent']==ex and ok(x)and x.get('telescopingExact')]
  dom=collections.Counter(max(('truncation','coefficient','arithmetic'),key=lambda k:x['errors'][k])for x in z)
  floor[f'{q}-{ex}']={'n':len(z),'largestProxyChannel':dict(dom),
     'totalOverRequestedLocalTol':quant([x['errors']['total']*2**ex for x in z]),
     'truncationOverRequestedLocalTol':quant([x['errors']['truncation']*2**ex for x in z]),
     'coefficientOverRequestedLocalTol':quant([x['errors']['coefficient']*2**ex for x in z]),
     'arithmeticOverRequestedLocalTol':quant([x['errors']['arithmetic']*2**ex for x in z])}
# Natural exact same-R pairs: equal-R is not equal accuracy on nonlinear models.
X={(x['id'],x['method'],x['bits'],x['toleranceExponent']):x for x in raw}
ctrl=d.read(d.L/'equal-R-controls.json');equal=[]
for z in ctrl:
 a,b=z['methods'];ex=z['toleranceExponent'];rec=dict(z,empirical=[])
 for q in map(int,d.TOLS):
  if ex not in d.TOLS[str(q)]:continue
  U=[]
  for m in M:
   mid=m['id'];u=X[mid,a,q,ex];v=X[mid,b,q,ex]
   r={'id':mid,'statuses':[u['status'],v['status']],'rhsCalls':[u['rhsCalls'],v['rhsCalls']],
      'sameAcceptedGrid':u['acceptedTicks']==v['acceptedTicks']}
   if mid=='ou-second-moment':
    r['matchesExactAffineGrid']=[u['acceptedTicks']==z['acceptedTicks'],v['acceptedTicks']==z['acceptedTicks']]
   if ok(u)and ok(v):
    for n in ('truncation','coefficient','arithmetic','total'):
     if n in u['errors']and n in v['errors'] and u['errors'][n] and v['errors'][n]:
      r[n+'BoverA']=v['errors'][n]/u['errors'][n]
   U.append(r)
  rec['empirical'].append({'bits':q,'rows':U})
 equal.append(rec)
# Per-method high-order trajectory success and cost. No universal aggregate winner.
meth={}
for k in S:
 meth[k]={}
 for q in map(int,d.TOLS):
  z=[x for x in raw if x['method']==k and x['bits']==q];v=[x for x in z if ok(x)]
  meth[k][str(q)]={'planned':len(z),'complete':len(v),'rhsCallsComplete':quant([x['rhsCalls']for x in v]),
     'statuses':dict(collections.Counter(x['status']for x in z)),'endpointTotalOverTol':quant([x['errors']['total']*2**x['toleranceExponent']for x in v]),
     'proxyTruncationOverTol':quant([x['errors']['truncation']*2**x['toleranceExponent']for x in v if 'truncation'in x['errors']])}
out={'counts':totals,'costSkill':skills,'pareto':pareto,'targets':targets,'minimumCostWins':winner_count,
     'targetQualificationCounts':qual_count,'localEstimator':by_local,'toleranceMonotonicity':monotonic,
     'channelFloor':floor,'equalStabilityPolynomialControls':equal,'methodResults':meth}
d.wr(d.L/'summary.json.gz',out)
print('COUNTS',totals)
for k in ('24-all','53-all','113-all','113-external','113-external-tol44','113-external-tol56','113-affine-same-linear-grade','113-nonautonomous-or-nonlinear'):
 print('COST',k,[(j,round(v['pairRatioR2Like'],4)if v['pairRatioR2Like']is not None else None,round(v['weightedPairConcordance'],4)if v['weightedPairConcordance']is not None else None,v['comparisonCount'])for j,v in skills[k]['scores'].items()])
print('MONOTONIC',monotonic)
for k,z in floor.items():print('FLOOR',k,z['n'],z['largestProxyChannel'],'total ratio median',z['totalOverRequestedLocalTol']['median'])
for k,z in by_local.items():
 if k.endswith('high'):print('LOCAL',k,z['trueExceeds'],z['acceptedSteps'],z['runsAnyExceeds'],z['medianRunEffectivity']['median'],z['maxTrueLocalErrorOverTol'])
print('TARGET qualification',qual_count,'wins',winner_count)
for z in equal:
 print('EQ-R',z['methods'],z['toleranceExponent'],[(v['bits'],[r['sameAcceptedGrid']for r in v['rows'][:1]],[r.get('matchesExactAffineGrid')for r in v['rows'][:1]],quant([r['truncationBoverA']for r in v['rows'][1:]if 'truncationBoverA'in r]))for v in z['empirical']])
print('SUMMARY',d.digest(d.L/'summary.json.gz'))
