"""No-fit fixed-work validation, keeping channels, costs and families separate."""
import json,gzip,math,itertools
from pathlib import Path
from collections import Counter,defaultdict
from gmpy2 import mpq as Q
L=Path(__file__).resolve().parent
def rd(p):return json.load(gzip.open(p,'rt'))if str(p).endswith('.gz')else json.load(open(p))
D=rd(L/'design.json');S=rd(L/'scores.json');F=rd(L/'observations.json.gz')
M={z['id']:z for z in D['models']};K={z['method']:z for z in D['methods']};W=D['targetRHSBudgets'];QS=D['precisions']
models=list(M);methods=list(K);orders=sorted({z['order']for z in K.values()});states={k:z['states']for k,z in M.items()}
R=[dict(z,model=m['id'])for m in F for z in m['rows']]
OUT={'design':{'methods':len(K),'models':len(M),'states':sum(map(len,states.values())),'budgetCount':len(W),'formats':QS},
 'counts':{},'predictive':{},'dominance':{},'bestObserved':{},'pairedControls':{},'workProgression':{},'leaveOut':{}}
assert len(R)==len(K)*sum(map(len,states.values()))*len(W)*len(QS)
C={(z['model'],z['state'],z['budget'],z['bits'],z['method']):z for z in R};assert len(C)==len(R)
FLOOR=1e-60 # below all measured resolved practical channels; no pseudocount
def bmid(x):
 if x is None:return None
 return float((Q(x[0])+Q(x[1]))/2)
def positive(z,c):
 if c not in z['errors']:return False
 if c in ('truncation','total'):return Q(z[c+'TrueReferenceBounds'][0])>0
 return z['errors'][c]>FLOOR
def stableR(k):
 x=S[k]['linearProfile'];v=tuple(Q(a)for a,b in x if Q(a)==Q(b))
 if len(v)!=len(x):return None
 while v and v[-1]==0:v=v[:-1]
 return v
RR={k:stableR(k)for k in K}
knownR={frozenset(x)for x in [('RK4','3/8'),('Dormand-Prince 65 (6)','Verner 65 (6)'),('ERK11-signed25','ERK11-weighted23')]}
def linearTie(x,y,c):
 if c!='truncation'or x['model']!='ou-second-moment' or x['h']!=y['h']or x['steps']!=y['steps']:return False
 a,b=x['method'],y['method'];return frozenset((a,b))in knownR or (RR[a]is not None and RR[a]==RR[b])
def model_weights(MM):
 cc=Counter(M[m]['domain']for m in MM)
 return {m:1/len(cc)/cc[M[m]['domain']]for m in MM}
def method_weights(KK):
 cc=Counter(K[k]['family']for k in KK)
 return {k:1/len(cc)/cc[K[k]['family']]for k in KK}
def pairs_of(KK):
 ps=[(k,j)for k,j in itertools.combinations(KK,2)if K[k]['family']!=K[j]['family']]
 key=lambda x:tuple(sorted(K[k]['family']for k in x));cnt=Counter(key(x)for x in ps)
 return [(a,b,1/len(cnt)/cnt[key((a,b))])for a,b in ps]if cnt else[]
def make_pairs(q,MM,KK,BB,group):
 groups=defaultdict(list)
 for k in KK:groups[group(k)].append(k)
 WM=model_weights(MM);ans={}
 for g,ks in groups.items():
  ps=pairs_of(ks)
  if not ps:continue
  Z=[]
  for m in MM:
   for i in states[m]:
    for W0 in BB:
     for k,j,v in ps:
      x=C[m,i,W0,q,k];y=C[m,i,W0,q,j];w=WM[m]/len(states[m])/len(BB)*v
      Z.append((x,y,w))
  ans[str(g)]=Z
 return ans
def predictor(z,key):
 s=S[z['method']];h=float(Q(z['h']));q=z['bits'];f=s['formats'][str(q)]
 if key=='equal':return 1.
 if key=='workOnly':return h**s['order']
 if key=='relativeMax':return bmid(s['principalRelativeMaxBounds'])*h**s['order']
 if key=='conventionalL2':return math.sqrt(bmid(s['principalConventionalL2SquaredBounds']))*h**s['order']
 if key=='linearWorkOnly':return h**s['linearOrder'] if s['linearOrder'] is not None else None
 if key=='linearLeading':
  n=s['linearOrder'];return bmid(s['firstLinearRelativeBounds'])*h**n/math.factorial(n+1) if n is not None else None
 if key=='leadingLeakage':
  n=f['leadingGrade'];return bmid(f['leadingRelativeBounds'])*h**(n-1)*2.**(-q)if n is not None and f['leadingRelativeBounds']is not None else None
 if key=='smallStepK0':return math.sqrt(float(Q(f['smallStepK0Squared'])))
 raise KeyError(key)
def skill(rows,c,key):
 total=sum(w for x,y,w in rows)
 err=den=logn=wn=rank=rw=0.;n=nr=ties=0;errWindow=0.;maxIntervalWidth=0.
 for x,y,w in rows:
  if not positive(x,c)or not positive(y,c):continue
  a,b=x['errors'][c],y['errors'][c];p,v=predictor(x,key),predictor(y,key)
  if p is None or v is None or p<=0 or v<=0:continue
  O=math.log(a/b);P=math.log(p/v);truthTie=linearTie(x,y,c)
  if truthTie:O=0.;ties+=1
  err+=w*(P-O)**2;den+=w*O**2;wn+=w;n+=1
  # Preserve exact order ambiguity as nonranking rather than numerical ties.
  rank0=0
  if not truthTie:
   if c in ('truncation','total'):
    lo,hi=map(Q,x[c+'TrueReferenceBounds']);l,h=map(Q,y[c+'TrueReferenceBounds'])
    if lo>h:rank0=1
    elif l>hi:rank0=-1
    maxIntervalWidth=max(maxIntervalWidth,float((hi-lo)/max(lo,Q(1,10**300))),float((h-l)/max(l,Q(1,10**300))))
   elif O:rank0=1 if O>0 else-1
  if rank0:
   r=1 if P>0 else-1 if P<0 else 0
   rank+=w*(1+rank0*r)/2;rw+=w;nr+=1
 return {'pairs':len(rows),'coveredPairs':n,'coverage':wn/total if total else None,
  'logRatioSkill':1-err/den if den>0 else None,'logRatioRMS':math.sqrt(den/wn)if wn else None,
  'rankConcordance':rank/rw if rw else None,'rankedPairs':nr,'rankWeightCoverage':rw/total if total else None,
  'exactAffineTies':ties,'maxRelativeTruthReferenceIntervalWidth':maxIntervalWidth}
def panel(groups,c,keys):
 P={g:{k:skill(z,c,k)for k in keys}for g,z in groups.items()}
 # Each group (order, or order/leading grade) is given equal weight.
 P['pooled']={k:skill([r for z in groups.values()for r in z],c,k)for k in keys} if groups else{}
 return P
# Fixed step sequence truncation cost scaling, independent pedigree pairs.
TR_KEYS=('equal','workOnly','relativeMax','conventionalL2')
for q in QS:
 q0=str(q);OUT['predictive'][q0]={}
 for C0,KEYS,GR in [('truncation',TR_KEYS,lambda k:K[k]['order']),('total',TR_KEYS,lambda k:K[k]['order']),
   ('coefficient',('equal','leadingLeakage'),lambda k:(K[k]['order'],S[k]['formats'][q0]['leadingGrade'])),
   ('arithmetic',('equal','smallStepK0'),lambda k:K[k]['order'])]:
  if C0=='truncation'and q!=QS[-1]:continue # intended maps identical across formats
  for lab,MM in [('all',models),('affine',['ou-second-moment']),('nonlinear',[m for m in models if m!='ou-second-moment'])]:
   for bb,BB in [('all',W)]+[(str(w),[w])for w in W]:
    G=make_pairs(q,MM,methods,BB,GR);OUT['predictive'][q0]['/'.join((C0,lab,bb))]=panel(G,C0,KEYS)
   if lab=='all':
    # External and standard methods apart from internal exact witnesses.
    kk=[k for k in methods if K[k]['group']!='internal-exact']
    OUT['predictive'][q0][C0+'/noInternal/all']=panel(make_pairs(q,MM,kk,W,GR),C0,KEYS)
 # Exact affine chain comparison only within common linear order.
 if q==QS[-1]:
  KK=[k for k in methods if S[k]['linearOrder']is not None]
  for bb,BB in [('all',W)]+[(str(w),[w])for w in W]:
   OUT['predictive'][q0]['linearAffine/'+bb]=panel(make_pairs(q,['ou-second-moment'],KK,BB,lambda k:S[k]['linearOrder']),
      'truncation',('equal','linearWorkOnly','linearLeading'))
 # Whole-domain/constructor omission for pooled primary descriptors.
 for c,key,GR in [('truncation','relativeMax',lambda k:K[k]['order']),('truncation','conventionalL2',lambda k:K[k]['order']),
  ('coefficient','leadingLeakage',lambda k:(K[k]['order'],S[k]['formats'][q0]['leadingGrade'])),('arithmetic','smallStepK0',lambda k:K[k]['order'])]:
  if c=='truncation'and q!=QS[-1]:continue
  for axis,vals in [('domain',{M[m]['domain']for m in models}),('family',{K[k]['family']for k in methods})]:
   temp=[]
   for v in vals:
    mm=[m for m in models if axis!='domain'or M[m]['domain']!=v]
    kk=[k for k in methods if axis!='family'or K[k]['family']!=v]
    G=make_pairs(q,mm,kk,W,GR);temp.append(skill([r for z in G.values()for r in z],c,key))
   z=[t['logRatioSkill']for t in temp if t['logRatioSkill']is not None]
   OUT['leaveOut']['/'.join((q0,c,key,axis))]={'skillRange':[min(z),max(z)]if z else None,
      'coverageRange':[min(t['coverage']for t in temp if t['coverage']is not None),max(t['coverage']for t in temp if t['coverage']is not None)]}
def wquant(z,p):
 if not z:return None
 s=0;v=sorted(z);t=sum(w for x,w in v)
 for x,w in v:
  s+=w
  if s>=p*t:return x
 return v[-1][0]
CHANNELS=('truncation','grid','coefficient','input','arithmetic')
def row_weights(rows):
 MM=sorted({z['model']for z in rows});KK=sorted({z['method']for z in rows});a=model_weights(MM);b=method_weights(KK)
 cnt=Counter((z['model'],z['method'])for z in rows)
 return [a[z['model']]*b[z['method']]/cnt[z['model'],z['method']]for z in rows]
def summarize_dominance(rows):
 ZZ=[z for z in rows if all(c in z['errors']for c in (*CHANNELS,'total'))]
 if not ZZ:return {'planned':len(rows),'complete':0}
 weights=row_weights(ZZ);den=sum(weights);counts=Counter();cancel=[];r=[]
 for z,w in zip(ZZ,weights):
  e=z['errors'];s=max(e[c]for c in CHANNELS);cs=[c for c in CHANNELS if e[c]==s]
  for c in cs:counts[c]+=w/len(cs)/den
  sm=sum(e[c]for c in CHANNELS)
  if sm:cancel.append((e['total']/sm,w))
  if e['truncation']:r.append((e['total']/e['truncation'],w))
 return {'planned':len(rows),'complete':len(ZZ),'largestChannelFraction':dict(counts),
    'totalOverSumChannelNorms10_50_90':[wquant(cancel,p)for p in (.1,.5,.9)],
    'totalOverTruncation10_50_90':[wquant(r,p)for p in (.1,.5,.9)]}
def wins(q,WW,channel,KK):
 WM=model_weights(models);cnt=Counter();oc=Counter();unique=available=0.;fail=0
 for m in models:
  for i in states[m]:
   z=[C[m,i,WW,q,k]for k in KK];z=[x for x in z if channel in x['errors']]
   w=WM[m]/len(states[m])
   if not z:fail+=1;continue
   a=[(x,tuple(map(Q,x[channel+'TrueReferenceBounds'])))for x in z]
   u=min(v[1]for x,v in a);cand=[x for x,v in a if v[0]<=u]
   # Rigorous true-flow interval ranking for the computed endpoints;
   # intended high-precision endpoints are numerically resolved as above.
   available+=w;unique+=w*(len(cand)==1)
   for x in cand:
    cnt[x['method']]+=w/len(cand);oc[str(K[x['method']]['order'])]+=w/len(cand)
 return {'availableWeight':available,'uniqueWeight':unique,'noValidContexts':fail,'methodWeight':dict(cnt),'orderWeight':dict(oc)}
for q in QS:
 q0=str(q);OUT['dominance'][q0]={};OUT['bestObserved'][q0]={}
 for WW in W:
  V=[z for z in R if z['bits']==q and z['budget']==WW]
  OUT['dominance'][q0][str(WW)]={str(p):summarize_dominance([z for z in V if K[z['method']]['order']==p])for p in orders}
  OUT['dominance'][q0][str(WW)]['all']=summarize_dominance(V)
  OUT['bestObserved'][q0][str(WW)]={'totalAll':wins(q,WW,'total',methods),
    'totalExternal':wins(q,WW,'total',[k for k in methods if K[k]['group']!='internal-exact'])}
  if q==QS[-1]:OUT['bestObserved'][q0][str(WW)]['truncationAll']=wins(q,WW,'truncation',methods)
def pair_ratios(q,WW,A,others,c,MM):
 wm=model_weights(MM);z=[];better=seen=0.;valid=0
 for m in MM:
  for i in states[m]:
   a=C[m,i,WW,q,A];b=[C[m,i,WW,q,k]for k in others];b=[x for x in b if positive(x,c)]
   w=wm[m]/len(states[m])
   if not positive(a,c)or not b:continue
   v=min(x['errors'][c]for x in b);r=a['errors'][c]/v
   z.append((r,w));seen+=w;better+=w*(r<1);valid+=1
 return {'validContexts':valid,'coverage':seen,'AOverMinimumOther10_50_90':[wquant(z,p)for p in (.1,.5,.9)],'AImprovement':better/seen if seen else None}
controls={
 'RK4-over-3/8':('RK4',['3/8']),
 'DP6-over-Verner6':('Dormand-Prince 65 (6)',['Verner 65 (6)']),
 'weighted23-over-signed25':('ERK11-weighted23',['ERK11-signed25']),
 'min17-over-signed25':('RKResearchERK11-min17',['ERK11-signed25']),
 'min17-over-weighted23':('RKResearchERK11-min17',['ERK11-weighted23']),
 'upper20-over-external12best':('RKResearchERK12-upper20',['Feagin12-nearby','Ono12','HeHuangQD12']),
 'Stepanov15-over-other10best':('Stepanov10',['Curtis10','Feagin10','Ono10','HeHuangQD10'])}
for q in QS:
 for WW in W:
  for lab,(A,B)in controls.items():
   for c in ('truncation','total','coefficient','arithmetic'):
    if c=='truncation'and q!=QS[-1]:continue
    for m,MM in [('all',models),('affine',['ou-second-moment']),('nonlinear',[x for x in models if x!='ou-second-moment'])]:
     OUT['pairedControls']['/'.join(map(str,(q,WW,lab,c,m)))]=pair_ratios(q,WW,A,B,c,MM)
# Count monotonicity only on complete per-method state sequences.
for q in QS:
 for p in (*orders,'all'):
  A=[z for z in R if z['bits']==q and z['budget']==W[0]and(p=='all'or K[z['method']]['order']==p)]
  for c in ('truncation','total'):
   if c=='truncation'and q!=QS[-1]:continue
   V=[]
   for a in A:
    zz=[C[a['model'],a['state'],WW,q,a['method']]for WW in W]
    if all(positive(x,c)for x in zz):V.append((a,[x['errors'][c]for x in zz]))
   if not V:continue
   weights=row_weights([x for x,z in V]);den=sum(weights)
   OUT['workProgression']['/'.join(map(str,(q,p,c)))]={
    'validSequences':len(V),'largestWorkOverSmallest10_50_90':[wquant([(z[-1]/z[0],w)for (a,z),w in zip(V,weights)],t)for t in (.1,.5,.9)],
    'strictlyDecreasingFraction':sum(w for (a,z),w in zip(V,weights)if all(x>y for x,y in zip(z,z[1:])))/den,
    'largestWorkBetterFraction':sum(w for (a,z),w in zip(V,weights)if z[-1]<z[0])/den,
    'largestWorkWorseFraction':sum(w for (a,z),w in zip(V,weights)if z[-1]>z[0])/den}
# Verification and completeness.
fail=Counter();failed_rows=Counter();margin=Counter()
for z in R:
 for k,v in z['status'].items():
  if 'failure'in v:
   fail['/'.join((str(z['bits']),k,v['failure']))]+=1
   if k=='F':failed_rows['/'.join((str(z['bits']),z['model'],z['method'],v['failure']))]+=1
checks=[x for m in F for x in m['checks']]
OUT['counts']={'plannedRecords':len(R),'completeRecords':sum(bool(z.get('telescopingExact'))for z in R),
 'actualSuccessful':sum('failure'not in z['status']['F']for z in R),
 'actualRHSCalls':sum(z['status']['F']['rhsCalls']for z in R),
 'targetBudgetUnusedMaxFraction':{str(WW):max(z['unusedBudget']/WW for z in R if z['budget']==WW)for WW in W},
 'failuresByMap':dict(fail),'actualFailuresByModelMethod':dict(failed_rows),
 'referenceChecks':dict(Counter(z['kind']for z in checks)),
 'maxReferenceCheckDifference':{k:max(x['differenceBound']for x in checks if x['kind']==k)for k in {x['kind']for x in checks}},
 'tinyTapMargins':{k:sum(m['margin'][k]for m in F)for k in ('checks','rowMargins','stateMargins','zeroProducts')},
 'tinyTapMinLog2SafetyMargin':min(m['margin']['minLog2SafetyMargin']for m in F if m['margin']['minLog2SafetyMargin']is not None)}
with gzip.GzipFile(L/'summary.json.gz','wb',mtime=0)as f:f.write((json.dumps(OUT,sort_keys=True,indent=1,allow_nan=False)+'\n').encode())
print('counts',OUT['counts'])
for q in QS:
 q0=str(q)
 for c in ('truncation','coefficient','arithmetic','total'):
  if c=='truncation'and q!=QS[-1]:continue
  print(q,c,{k:(v['logRatioSkill'],v['rankConcordance'],v['coverage'])for k,v in OUT['predictive'][q0][c+'/all/all']['pooled'].items()})
 for WW in W:
  print(q,WW,'dominance all',OUT['dominance'][q0][str(WW)]['all'])
  print(q,WW,'best total order weights',OUT['bestObserved'][q0][str(WW)]['totalAll']['orderWeight'])
