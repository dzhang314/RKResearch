"""Geometric relation of step and consistency leakage at fixed work.
No RK trajectories: use only the sealed signed error vectors and exact
stored coefficient/step phases of the preceding fixed-work experiment.
"""
import argparse,sys,json,gzip,math,hashlib,itertools
from pathlib import Path
from collections import Counter,defaultdict
from gmpy2 import mpq as Q
L=Path(__file__).resolve().parent
P=argparse.ArgumentParser();P.add_argument('--repo',type=Path,required=True);P.add_argument('--work',type=Path);a=P.parse_args()
R=a.repo.resolve();W=(a.work or R/'erk-accuracy-fixed-rhs-work').resolve()
sys.path.insert(0,str(W))
import workload as w
R,T,M,F,H=w.load(R)
M={m['id']:m for m in M}
D=w.read(W/'design.json');SS=w.read(W/'scores.json');Bfile=R/'erk-accuracy-consistency-preserving-rounding'/'balanced-weights.json.gz';B=w.read(Bfile)
R0=w.read(W/'references.json.gz');F0={m['id']:m['references']for m in R0}
O=w.read(W/'observations.json.gz')
H2={x:w.digest(W/x)for x in ('workload.py','design.json','scores.json','references.json.gz','observations.json.gz')}
H2['balanced-weights.json.gz']=w.digest(Bfile)
w.dump(L/'input-hashes.json',H2)
def dot(m,a,b):return math.fsum(x*y*z for x,y,z in zip(a,b,M[m]['weights']))/sum(M[m]['weights'])
def norm(m,a):return math.sqrt(max(0.,dot(m,a,a)))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def scale(a,x):return tuple(float(x)*v for v in a)
def cosine(m,a,b):
 x,y=norm(m,a),norm(m,b)
 if not x or not y:return None
 return min(1.,max(-1.,dot(m,a,b)/(x*y)))
def sgn(x):return (x>0)-(x<0)
F={}
for mid,m in M.items():
 p=w.field(m).evaluator(Q);Z={}
 for i in m['stateIDs']:
  y=tuple(map(Q,F0[mid][str(i)]['endpoint']));z=tuple(map(Q,p(y)));assert len(y)==len(z)
  Z[i]=tuple(map(float,z))
 F[mid]=Z
CHANNELS=('truncation','grid','coefficient','input','arithmetic')
P0=[];PHASE={};clock=Counter();clockmax=0.
for z in O:
 mid=z['id'];m=M[mid];Tspan=Q(m['horizon'])
 for x in z['rows']:
  k=x['method'];q=x['bits'];WW=x['budget'];j=x['state'];hq=Q(x['storedStep']);Tq=x['steps']*hq
  dt=Tq-Tspan;assert dt==Q(x['stepElapsedError'])
  delta=Q(B[k]['formats'][str(q)]['nearestConsistencyResidual'])
  grade=SS[k]['formats'][str(q)]['leadingGrade'];assert (grade==1)==bool(delta)
  teff=(1+delta)*Tq-Tspan;assert teff==dt+delta*Tq
  first=dt+delta*Tspan
  g=tuple(x['signedErrors']['grid']);c=tuple(x['signedErrors']['coefficient']);v=F[mid][j]
  gn,cn=norm(mid,g),norm(mid,c);fn=norm(mid,v)
  # Reused exact maps with equal stored/nominal step give exactly zero.
  if not dt:assert gn==0
  if 'clockErrors'in x:
   for name,val in [('grid',dt),('coefficient',delta*Tq)]:
    err=abs(float(x['clockErrors'][name])-float(val));assert err<1e-60+1e-14*abs(float(val))
    clock[name]+=1;clockmax=max(clockmax,err)
  if not fn:continue
  y={'model':mid,'method':k,'bits':q,'budget':WW,'state':j,'grade1':bool(delta),
   'gridNonzero':bool(dt),'sameSign':sgn(dt*delta)>0,'oppositeSign':sgn(dt*delta)<0,
   'firstOrderCancel':bool(dt and delta and not first),'exactEffectiveCancel':bool(dt and delta and not teff)}
  # Record the exact binary phases once per tableau/format/work; every
  # horizon here is a power of two, hence the same normalized phase.
  phase=dict(method=k,bits=q,budget=WW,steps=x['steps'],relativeGridShift=str(dt/Tspan),
    consistencyDefect=str(delta),relativeEffectiveTimeShift=str(teff/Tspan),relativeFirstOrderTimeShift=str(first/Tspan),
    bothNonzero=bool(dt and delta),opposite=bool(dt*delta<0),sameSign=bool(dt*delta>0),
    firstOrderCancel=bool(dt and delta and not first),exactEffectiveCancel=bool(dt and delta and not teff))
  den=abs(dt)+abs(delta*Tq)
  if den:phase['relativeCancellation']=str(abs(teff)/den)
  key=k,q,WW
  if key in PHASE:assert PHASE[key]==phase
  else:PHASE[key]=phase
  # Geometry of individual observed channels, independent of magnitude.
  E={c:tuple(x['signedErrors'][c])for c in CHANNELS}
  for c0,e in E.items():
   n=norm(mid,e);assert math.isclose(n,x['errors'][c0],rel_tol=2e-12,abs_tol=1e-80)
   r=cosine(mid,e,v)
   if r is not None:y['projection/'+c0]=r*r
  for i,j0 in itertools.combinations(CHANNELS,2):
   r=cosine(mid,E[i],E[j0])
   if r is not None:y['gram/'+i+'/'+j0]=r*r
  if dt and gn:
   yp=scale(v,dt);y['gridSignedDirection']=sgn(dt)*cosine(mid,g,v)
   y['gridMagnitudeRatio']=gn/norm(mid,yp)
   y['gridRelativeDiscrepancy']=norm(mid,sub(g,yp))/norm(mid,yp)
  if delta and cn:
   yp=scale(v,delta*Tq);y['coefficientSignedDirection']=sgn(delta)*cosine(mid,c,v)
   y['coefficientMagnitudeRatio']=cn/norm(mid,yp)
  if dt and delta and gn and cn:
   y['pairCosine']=cosine(mid,g,c)
   y['pairExpectedSignCosine']=sgn(dt*delta)*y['pairCosine']
   actual=add(g,c);n=norm(mid,actual)
   y['exactCancellationRatio']=float(abs(teff)/den);y['actualCancellationRatio']=n/(gn+cn)
   y['actualSmallerThanBoth']=n<min(gn,cn);y['actualSmallerThanMaximum']=n<max(gn,cn)
   p0=scale(v,teff)
   y['combinedNormalizedDiscrepancy']=norm(mid,sub(actual,p0))/(float(den)*fn)
   if teff and n:
    y['combinedMagnitudeRatio']=n/norm(mid,p0)
    y['combinedSignedDirection']=sgn(teff)*cosine(mid,actual,v)
  P0.append(y)
assert len(PHASE)==len(SS)*len(D['precisions'])*len(D['targetRHSBudgets'])
def weights(rows):
 MM={z['model']for z in rows};KK={z['method']for z in rows};D=Counter(M[m]['domain']for m in MM);F=Counter(SS[k]['family']for k in KK)
 C=Counter((z['model'],z['method'])for z in rows)
 for z in rows:
  m,k=z['model'],z['method'];yield z,1/len(D)/D[M[m]['domain']]/len(F)/F[SS[k]['family']]/C[m,k]
def qtile(v,p):
 if not v:return None
 a=sorted(v);t=sum(w for x,w in a);s=0.
 for x,w in a:
  s+=w
  if s>=p*t:return x
 return a[-1][0]
def metric(rows,key):
 a=[(z[key],w)for z,w in weights(rows)if key in z]if rows else[]
 return {'count':len(a),'weightCoverage':sum(w for x,w in a)/sum(w for z,w in weights(rows))if rows else None,
  'quantiles10_50_90':[qtile(a,p)for p in (.1,.5,.9)],
  'weightedMean':sum(x*w for x,w in a)/sum(w for x,w in a)if a else None}
def rate(rows,key):return metric(rows,key)['weightedMean']
def panel(rows,keys):return {k:metric(rows,k)for k in keys}
OUT={'scope':'Cached fixed-work signed endpoint geometry, no new solve or intrinsic score.',
 'rows':len(P0),'exactPhasePatterns':len(PHASE),'clockChecks':dict(clock),'maxClockScalarReplayDifference':clockmax,
 'phases':list(PHASE.values()),'panels':{}}
KS=['gridSignedDirection','gridMagnitudeRatio','gridRelativeDiscrepancy','coefficientSignedDirection','coefficientMagnitudeRatio']
PS=['pairCosine','pairExpectedSignCosine','exactCancellationRatio','actualCancellationRatio','actualSmallerThanBoth','actualSmallerThanMaximum',
    'combinedNormalizedDiscrepancy','combinedMagnitudeRatio','combinedSignedDirection']
GEOM=['projection/'+c for c in CHANNELS]+['gram/'+a+'/'+b for a,b in itertools.combinations(CHANNELS,2)]
for q in D['precisions']:
 for WW in D['targetRHSBudgets']:
  r=[z for z in P0 if z['bits']==q and z['budget']==WW]
  for lab,V in [('all',r),('external',[z for z in r if SS[z['method']]['group']!='internal-exact'])]:
   both=[z for z in V if z['gridNonzero']and z['grade1']]
   opposite=[z for z in both if z['oppositeSign']]
   consistent=[z for z in V if not z['grade1']]
   grade1=[z for z in V if z['grade1']]
   phase=[z for z in PHASE.values()if z['bits']==q and z['budget']==WW and(lab=='all'or SS[z['method']]['group']!='internal-exact')]
   P1=[z for z in phase if z['bothNonzero']]
   Qr={'rows':len(V),'phaseCount':len(phase),'bothNonzeroPhases':len(P1),
       'oppositeSignPhases':sum(z['opposite']for z in P1),'sameSignPhases':sum(z['sameSign']for z in P1),
       'firstOrderCancellationPhases':sum(z['firstOrderCancel']for z in P1),'exactEffectiveCancellationPhases':sum(z['exactEffectiveCancel']for z in P1),
       'individual':panel(V,KS),'jointBoth':panel(both,PS),'jointOpposite':panel(opposite,PS),
       'jointFirstOrderCancel':panel([z for z in both if z['firstOrderCancel']],PS),
       'geometryAll':panel(V,GEOM),'geometryGrade1':panel(grade1,GEOM),'geometryConsistency':panel(consistent,GEOM)}
   # Exact phase examples, not replicated over states or domains.
   C=sorted([z for z in P1 if z['opposite']],key=lambda z:Q(z['relativeCancellation']))
   Qr['strongestOpposingPhases']=C[:3]
   OUT['panels'][f'{q}/{WW}/{lab}']=Qr
OUT['firstOrderCancellationContexts']={}
for (k,q,W0),ph in PHASE.items():
 if not ph['firstOrderCancel']:continue
 z=[x for x in P0 if (x['method'],x['bits'],x['budget'])==(k,q,W0)]
 OUT['firstOrderCancellationContexts']['/'.join(map(str,(q,W0,k)))]=panel(z,PS)
w.wr(L/'summary.json.gz',OUT)
for k,z in OUT['panels'].items():
 print(k,'phase counts',[(x,z[x])for x in ('bothNonzeroPhases','oppositeSignPhases','firstOrderCancellationPhases','exactEffectiveCancellationPhases')])
 print('grid',z['individual']['gridSignedDirection']['quantiles10_50_90'],z['individual']['gridMagnitudeRatio']['quantiles10_50_90'])
 print('joint opposite',{k:v['quantiles10_50_90']for k,v in z['jointOpposite'].items()if k!='actualSmallerThanBoth'and k!='actualSmallerThanMaximum'})
 print('strong cancel fraction',z['jointOpposite']['actualSmallerThanBoth']['weightedMean'])
 print('geometry grade1 projections',{k:v['quantiles10_50_90'][1]for k,v in z['geometryGrade1'].items()if k.startswith('projection/')})
