"""Prospective common step-doubling work/accuracy test with channel separation."""
import argparse,sys,math,time,hashlib,json,importlib.util
from pathlib import Path
from collections import Counter
from functools import cache
import gmpy2 as G
from gmpy2 import mpq as Q
from flint import ctx
import design as d
from controller import next_ticks,round_even,err2,state_err2,sq
from flow_control import local_error,flow,norm_interval,cv,run_exact_equal_R
p=argparse.ArgumentParser()
p.add_argument('--repo',required=True,type=Path)
p.add_argument('--model',nargs='*')
p.add_argument('--method',nargs='*')
p.add_argument('--cache',type=Path)
p.add_argument('--no-exact-control',action='store_true')
a=p.parse_args();R=a.repo.resolve();L=d.L
MODELS,S,D,H=d.inputs(R)
assert d.read(L/'design.json')==D and d.read(L/'input-hashes.json')==H
refs={z['id']:z for z in d.read(L/'references.json.gz')}
assert len(refs)==len(MODELS) and all(z['status']=='complete'for z in refs.values())
for x in (R/'erk-accuracy-canonical-conditioning-empirical',R/'erk-accuracy-scalar-minimax-profile',R/'erk-accuracy-external-exact-high-orders'):
 sys.path.insert(0,str(x))
from catalog import catalog
from conditioning import Domain
E=R/'erk-accuracy-embedded-adaptive'
sys.path.insert(0,str(E))
sp=importlib.util.spec_from_file_location('long_adaptive_polynomial_program',E/'rkstep.py')
mod=importlib.util.module_from_spec(sp);sp.loader.exec_module(mod);Program=mod.Program
ctx.prec=448
T,source_hashes=catalog(R)
for x in (R/'erk-accuracy-canonical-conditioning-empirical'/'catalog.py',
          R/'erk-accuracy-canonical-conditioning-empirical'/'conditioning.py',
          R/'erk-accuracy-scalar-minimax-profile'/'scalar-groups.json.gz'):
 source_hashes[str(x.relative_to(R))]=d.digest(x)
d.dump(L/'table-input-hashes.json',source_hashes)
METHODS=[k for k in d.METHODS if not a.method or k in a.method]
formats=tuple(map(int,d.TOLS))
def rn(x,q):
 with G.context(precision=q):return Q(G.mpfr(Q(x)))
def rounded(D,Z,q):
 A,b=Z;U={}
 if D.kind=='rational':return (tuple(tuple(rn(v,q)for v in row)for row in A),tuple(rn(v,q)for v in b)),U
 if D.kind=='algebra':return (tuple(tuple(D.ring.dyadic_round(v,q)for v in row)for row in A),tuple(D.ring.dyadic_round(v,q)for v in b)),U
 def r(x,i,j):
  l,h=(rn(v,q)for v in x)
  if l==h:return l
  assert l<=0<=h and max(abs(l),abs(h))<Q(1,10**190)and(i,j)==(11,10)
  U[i,j]=max(abs(l),abs(h));return Q(0)
 return (tuple(tuple(r(v,i,j)for j,v in enumerate(row))for i,row in enumerate(A)),tuple(r(v,len(b),j)for j,v in enumerate(b))),U
def used(Z):return 1+max(i for i,v in enumerate(Z[1])if v)
def maxabs(v):return max(map(abs,v))
TABLE={}
for k in METHODS:
 z=T[k];assert (z['order'],z['family'],z['group'])==(S[k]['order'],S[k]['family'],S[k]['group'])
 dom=Domain(z);V={q:rounded(dom,z['table'],q)for q in (*formats,d.HIGH,d.HI2)}
 assert all(used(Z)==S[k]['usedStages']for Z,U in V.values())
 TABLE[k]=V;Domain.value.cache_clear()
 print('rounded',k,flush=True)
def empty_margin():return {'checks':0,'rowMargins':0,'stateMargins':0,'zeroProducts':0,'minLog2SafetyMargin':None}
def merge_margin(A,B):
 for k in ('checks','rowMargins','stateMargins','zeroProducts'):A[k]+=B[k]
 v=B['minLog2SafetyMargin']
 if v is not None:A['minLog2SafetyMargin']=v if A['minLog2SafetyMargin']is None else min(A['minLog2SafetyMargin'],v)
 assert A['checks']==A['rowMargins']+A['stateMargins']+A['zeroProducts']
def margin(x,upper,M,k):
 if not upper:M['zeroProducts']+=1;return True
 if not x:return False
 v=Q(x);gap=min(Q(G.next_above(x))-v,v-Q(G.next_below(x)))
 if not(2*upper<gap):return False
 q=float(G.log2(G.mpfr(gap/(2*upper))));m=M['minLog2SafetyMargin'];M['minLog2SafetyMargin']=q if m is None else min(q,m)
 M[k]+=1;return True
def valid(x):return all(G.is_finite(v)for v in x) and maxabs(x)<=2**128
class Stop(Exception):
 pass
class Stepper:
 def __init__(self,P,Z,U,bits):
  self.P=P;self.bits=bits;self.s=used(Z);self.calls=0;self.M=empty_margin();self.tapFailed=0
  with G.context(precision=bits):
   F=G.mpfr;self.zero=F(0)
   self.A=tuple(tuple((j,F(v))for j,v in enumerate(row)if v)for row in Z[0][:self.s])
   self.b=tuple((j,F(v))for j,v in enumerate(Z[1][:self.s])if v)
   self.B=Q(max(U.values()))if U else None
  if U:assert set(U)=={(11,10)}
 def sumrow(self,row,K,N):
  z=[self.zero]*N
  for j,v in row:
   for l,g in enumerate(K[j]):z[l]+=v*g
  return z
 def step(self,x,h,first=None):
  # Returns (failure, endpoint, increment, reusable K_1); call count in self.calls.
  F=G.mpfr;N=len(x);K=[];assert G.get_context().precision==self.bits
  try:
   for i,row in enumerate(self.A):
    if i==0 and first is not None:K.append(first);continue
    z=self.sumrow(row,K,N)if row else None
    Y=tuple(v+h*g for v,g in zip(x,z))if row else x
    if not valid(Y):raise Stop('invalid-stage-guard')
    if self.B is not None and i==11:
     assert all(j<10 for j,v in row)
     for l,(v,g)in enumerate(zip(z,K[10])):
      ub=Q(F(self.B*abs(Q(g))))
      if not ub:self.M['zeroProducts']+=1
      elif v:
       if not margin(v,ub,self.M,'rowMargins'):self.tapFailed+=1;raise Stop('unresolved-tiny-tap-row-rounding')
      else:
       ub=Q(F(abs(Q(h))*ub))
       if not margin(x[l],ub,self.M,'stateMargins'):self.tapFailed+=1;raise Stop('unresolved-tiny-tap-state-rounding')
      self.M['checks']+=1
    self.calls+=1
    k=self.P.calc(self.zero,Y,F)
    if not valid(k):raise Stop('invalid-slope-guard')
    K.append(k)
   delta=tuple(h*z for z in self.sumrow(self.b,K,N));Y=tuple(v+z for v,z in zip(x,delta))
   if not valid(Y):raise Stop('invalid-endpoint-guard')
   return None,Y,delta,K[0]
  except Stop as ex:return str(ex),None,None,K[0]if K else None
  except (ArithmeticError,ZeroDivisionError,OverflowError,ValueError) as ex:
   return 'numeric-domain-exception',None,None,K[0]if K else None

def froot(x):
 with G.context(precision=128):return float(G.sqrt(G.mpfr(x)))
def norm(v,pd):return froot(sq(tuple(map(Q,v)),pd))
def directed_norm(v,pd):
 z=sq(tuple(map(Q,v)),pd)
 with G.context(precision=128,round=G.RoundDown):lo=Q(G.sqrt(G.mpfr(z)))
 with G.context(precision=128,round=G.RoundUp):hi=Q(G.sqrt(G.mpfr(z)))
 return lo,hi
def reference_bounds(y,truth,r,pd):
 lo,hi=directed_norm(diff(y,truth),pd);return [str(max(Q(0),lo-r)),str(hi+r)]
def diff(x,y):return tuple(Q(a)-Q(b)for a,b in zip(x,y))
def percentile(x,a):
 z=sorted(x)
 if not z:return None
 t=a*(len(z)-1);i=int(t);j=min(i+1,len(z)-1)
 return z[i]+(t-i)*(z[j]-z[i])
def summary(x):return {'count':len(x),'min':min(x,default=None),'p10':percentile(x,.1),'median':percentile(x,.5),'p90':percentile(x,.9),'max':max(x,default=None)}
def solve(P,k,m,q,ex):
 p=S[k]['order'];s=S[k]['usedStages'];T=Q(m['horizon']);unit=T/d.TICKS;pd=m['physicalDimension']
 Z,U=TABLE[k][q];step=Stepper(P,Z,U,q);unit_tol=Q(2)**(-ex);tol2=unit_tol**2
 stats=Counter(interior=0,fallback=0,attempts=0,accepted=0,rejectedEstimate=0,rejectedGuard=0,
               acceptedZeroEstimate=0,acceptedZeroStateDiff=0,acceptedStagnantPhysical=0,
               acceptedIncrementZeroStateNonzero=0,acceptedStateZeroIncrementNonzero=0,
               acceptedTrueLocalWithin=0,acceptedTrueLocalExceeds=0,acceptedTrueLocalAmbiguous=0,
               acceptedTrueLocalPositiveEstimateZero=0,acceptedTrueLocalDefinitePositive=0,
               acceptedNegativeParticleState=0)
 grid=[];costs=Counter(acc=0,rej=0,partial=0);failures=Counter();effect=[];est_over_tol=[];true_over_tol=[];incr_vs_state=[];end_status=None
 analytic=m['id']in ('ou-second-moment','noncommuting-linear-time')
 with G.context(precision=q):
  F=G.mpfr;x=tuple(F(Q(v))for v in m['initialState'])
  assert tuple(map(Q,x))==tuple(map(Q,m['initialState']))
  tick=0;h=d.INITIAL_TICKS;first=None
  while tick<d.TICKS:
   h=min(h,d.TICKS-tick);expected=3*s-1-int(first is not None);old=step.calls
   if old+expected>d.MAX_RHS:end_status='rhs-budget';break
   H=unit*h;Hq=F(H);half=F(H/2);assert Q(Hq)==H and Q(half)==H/2
   stats['attempts']+=1
   fail,u,du,first0=step.step(x,Hq,first)
   if fail is None:fail,y,dy,_=step.step(x,half,first0)
   if fail is None:fail,v,dv,_=step.step(y,half)
   work=step.calls-old;assert work<=expected
   if fail:
    costs['rej']+=work;costs['partial']+=work;stats['rejectedGuard']+=1;failures[fail]+=1
    if fail.startswith('unresolved-tiny-tap'):end_status=fail;break
    if h==1:end_status='minimum-step-guard';break
    first=first0;h=min(h-1,max(1,round_even(Q(h,5))));continue
   assert work==expected
   e2=err2(du,dy,dv,p,pd);es2=state_err2(v,u,p,pd);hn=next_ticks(h,e2,tol2,p,stats)
   if e2<=tol2:
    stats['accepted']+=1;costs['acc']+=work
    stats['acceptedZeroEstimate']+=not e2;stats['acceptedZeroStateDiff']+=not es2
    stats['acceptedStagnantPhysical']+=v[:pd]==x[:pd]
    stats['acceptedIncrementZeroStateNonzero']+=not e2 and bool(es2)
    stats['acceptedStateZeroIncrementNonzero']+=not es2 and bool(e2)
    est_over_tol.append(froot(e2/tol2))
    if e2 and es2:incr_vs_state.append(froot(e2/es2))
    if m['id']=='becker-doering-closed':stats['acceptedNegativeParticleState']+=any(a<0 for a in v)
    if analytic:
     lo,hi=local_error(m['id'],x,H,v,pd)
     if lo>0:stats['acceptedTrueLocalDefinitePositive']+=1
     if lo>unit_tol:stats['acceptedTrueLocalExceeds']+=1
     elif hi<=unit_tol:stats['acceptedTrueLocalWithin']+=1
     else:stats['acceptedTrueLocalAmbiguous']+=1
     true_over_tol.append(float((lo+hi)/(2*unit_tol)))
     if lo>0:
      if not e2:stats['acceptedTrueLocalPositiveEstimateZero']+=1
      if hi-lo<lo/Q(1,10**12):effect.append(froot(e2)/float((lo+hi)/2))
    tick+=h;grid.append(h);x=v;first=None;h=hn
   else:
    stats['rejectedEstimate']+=1;costs['rej']+=work;first=first0
    if h==1:end_status='minimum-step-estimate';break
    h=min(h-1,hn)
  assert step.calls==costs['acc']+costs['rej'] and step.calls<=d.MAX_RHS
  assert tick==sum(grid);assert stats['accepted']==len(grid)
  assert stats['attempts']==stats['accepted']+stats['rejectedGuard']+stats['rejectedEstimate']
  if analytic:assert stats['accepted']==sum(stats[z]for z in ('acceptedTrueLocalWithin','acceptedTrueLocalExceeds','acceptedTrueLocalAmbiguous'))
  end_status=end_status or 'complete';assert (end_status=='complete')==(tick==d.TICKS)
  out={'method':k,'bits':q,'toleranceExponent':ex,'status':end_status,'completedTicks':tick,
       'acceptedTicks':grid,'rhsCalls':step.calls,'acceptedRHSCalls':costs['acc'],'rejectedRHSCalls':costs['rej'],
       'guardFailureRHSCalls':costs['partial'],'counters':dict(stats),'failedAttempts':dict(failures),
       'acceptedEstimateOverTol':summary(est_over_tol),'incrementEstimateOverStateEstimate':summary(incr_vs_state),
       'margin':step.M,'tapFailed':step.tapFailed,'analyticLocalControl':analytic}
  if analytic:out.update(actualLocalErrorOverTol=summary(true_over_tol),estimatorEffectivity=summary(effect))
  if tick==d.TICKS:out['endpointF']=list(map(str,map(Q,x)))
  return out

def replay(P,m,k,q,grid,bits):
 Z,U=TABLE[k][q];step=Stepper(P,Z,U,bits);unit=Q(m['horizon'])/d.TICKS
 with G.context(precision=bits):
  F=G.mpfr;x=tuple(F(Q(v))for v in m['initialState']);assert tuple(map(Q,x))==tuple(map(Q,m['initialState']))
  for i,H in enumerate(grid):
   h=F(unit*H/2);assert Q(h)==unit*H/2
   f,y,dy,k0=step.step(x,h)
   if f:return {'failure':f,'completedMacroSteps':i,'margin':step.M}
   f,y,dy,k0=step.step(y,h)
   if f:return {'failure':f,'completedMacroSteps':i,'margin':step.M}
   x=y
  assert step.calls==2*len(grid)*S[k]['usedStages']
  return {'endpoint':tuple(map(Q,x)),'margin':step.M}
def record(m,F,I,C,ref):
 truth=tuple(map(Q,ref['endpoint']));rad=Q(ref['radiusUpper']);pd=m['physicalDimension']
 z={'endpointTruthRMSBounds':reference_bounds(F,truth,rad,pd),'errors':{},'signedErrors':{},'gridInputChannelExactZero':True}
 V={}
 if I is not None:V['truncation']=diff(I,truth)
 if C is not None and I is not None:V['coefficient']=diff(C,I)
 if C is not None:V['arithmetic']=diff(F,C)
 V['total']=diff(F,truth)
 for k,v in V.items():z['errors'][k]=norm(v,pd);z['signedErrors'][k]=list(map(float,v))
 if len(V)==4:
  # Identity of the signed differences of the represented endpoints;
  # I and C are 256-bit numerical map proxies, not exact real maps.
  assert tuple(sum(row)for row in zip(*(V[k]for k in ('truncation','coefficient','arithmetic'))))==V['total']
  z['telescopingExact']=True
 if I is not None:z['proxyTruncationVsTruthBounds']=reference_bounds(I,truth,rad,pd)
 if m.get('augmentedClock'):z['clockErrors']={k:float(v[-1])for k,v in V.items()}
 return z

# Verify independent analytic formulas over each reference horizon.
for m in MODELS:
 if m['id']in ('ou-second-moment','noncommuting-linear-time'):
  ref=refs[m['id']];out=flow(m['id'],m['initialState'],m['horizon'],448)
  assert all(norm_interval((cv(Q(s))-v,),1)[0]<=Q(ref['radiusUpper'])for s,v in zip(ref['endpoint'],out))
if not a.no_exact_control and not a.model and not a.method:
 d.dump(L/'equal-R-controls.json',run_exact_equal_R(S,MODELS[0],refs[MODELS[0]['id']]))
# Exact first two rounded-order defects and optional third-grade check.
def leakage(k,q):
 (A,b),U=TABLE[k][q];c=tuple(sum(row,Q(0))for row in A);r1=sum(b,Q(0))-1;r2=2*sum(x*y for x,y in zip(b,c))-1
 # Sole unresolved stage coefficient lies in c_11; compensate its
 # uncertain effect using exact interval propagation of absolute terms.
 bnd2=sum(2*abs(b[i])*v for (i,j),v in U.items())
 if r1:return {'firstDefiniteGrade':1,'relativeMax':str(abs(r1)),'deltaB':str(r1),'r2Proxy':str(r2),'r2Radius':str(bnd2)}
 if abs(r2)>bnd2:return {'firstDefiniteGrade':2,'relativeMaxBounds':list(map(str,(abs(r2)-bnd2,abs(r2)+bnd2))),'deltaB':'0'}
 if bnd2:return {'firstDefiniteGrade':None,'deltaB':'0','unresolvedGrade':2,'r2Proxy':str(r2),'r2Radius':str(bnd2)}
 r3=[6*sum(w*y for w,y in zip(b,tuple(sum(x*z for x,z in zip(row,c))for row in A)))-1,
     3*sum(w*x*x for w,x in zip(b,c))-1]
 g=3 if any(r3)else None
 return {'firstDefiniteGrade':g,'relativeMax':str(max(map(abs,r3)))if g else None,'deltaB':'0','lowerBoundGrade':g or 4}
d.dump(L/'rounded-leakage.json',{k:{str(q):leakage(k,q)for q in formats}for k in METHODS})
CACHE=a.cache or L/'cache';CACHE.mkdir(exist_ok=True,parents=True)
VERSION=hashlib.sha256(b''.join((L/f).read_bytes() for f in ('design.json','input-hashes.json','controller.py','flow_control.py','run_adaptive.py','references.json.gz','table-input-hashes.json'))+json.dumps(METHODS).encode()).hexdigest()
OUT=[]
for m in MODELS:
 if a.model and m['id']not in a.model:continue
 mid=m['id'];f=CACHE/(mid+'.json.gz');now=time.monotonic()
 if f.exists():
  z=d.read(f)
  if z['version']==VERSION:OUT.append(z['data']);print(mid,'resumed',flush=True);continue
 P=Program(m);assert not P.has_time
 ref=refs[mid];rows=[];M=empty_margin();maps=[];checks=[];mapFailures=Counter()
 for k in METHODS:
  memo={}
  def get(q,grid,bits):
   key=(q,tuple(grid),bits)
   if key not in memo:
    z=replay(P,m,k,q,grid,bits);memo[key]=z;merge_margin(M,z['margin'])
    if 'failure'in z:mapFailures[z['failure']]+=1
   return memo[key]
  for q in formats:
   for ex in d.TOLS[str(q)]:
    z=solve(P,k,m,q,ex);merge_margin(M,z['margin'])
    if z['status']=='complete':
     grid=z['acceptedTicks'];I=get(d.HIGH,grid,d.HIGH);C=get(q,grid,d.HIGH)
     for name,r in (('intended',I),('stored',C)):
      if 'endpoint'in r:z['endpoint'+('I'if name=='intended'else'C')]=list(map(str,r['endpoint']))
      else:z[name+'ProxyFailure']=r['failure']
     F=tuple(map(Q,z['endpointF']));z.update(record(m,F,I.get('endpoint'),C.get('endpoint'),ref))
     if q==113 and ex==max(d.TOLS[str(q)]):
      I2=get(d.HI2,grid,d.HI2);C2=get(q,grid,d.HI2)
      for name,r,t in (('intended256vs320',I,I2),('stored256vs320',C,C2)):
       if 'endpoint'in r and 'endpoint'in t:
        e=maxabs(diff(r['endpoint'],t['endpoint']));assert e<Q(1,10**60)*(1+maxabs(t['endpoint'])),(mid,k,name,float(e))
        checks.append({'method':k,'bits':q,'toleranceExponent':ex,'kind':name,'maxDifference':float(e)})
       else:checks.append({'method':k,'kind':name,'failure':r.get('failure')or t.get('failure')})
    rows.append(z)
  print(mid,k,'rows',len(rows),'complete',sum(z['status']=='complete'for z in rows),'seconds',round(time.monotonic()-now,2),flush=True)
 z={'id':mid,'rows':rows,'margin':M,'proxyFailures':dict(mapFailures),'independentMapChecks':checks};OUT.append(z)
 d.wr(f,{'version':VERSION,'data':z});print(mid,'DONE',len(rows),'rows',len(checks),'map checks',M,'seconds',round(time.monotonic()-now,2),flush=True)
name='observations.json.gz'if not a.model and not a.method else 'pilot-observations.json.gz'
d.wr(L/name,OUT)
print('DONE',sum(len(z['rows'])for z in OUT),d.digest(L/name),flush=True)
