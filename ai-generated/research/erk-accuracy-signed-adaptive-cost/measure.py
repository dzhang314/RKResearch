"""New adaptive solves after signed prediction freeze; never overwrite it."""
import argparse,sys,time,hashlib,math,importlib.util
from collections import Counter
from pathlib import Path
import gmpy2 as G
from gmpy2 import mpq as Q
from flint import ctx
import design as d
p=argparse.ArgumentParser();p.add_argument('--repo',required=True,type=Path);p.add_argument('--models',required=True,type=Path);p.add_argument('--controller',type=Path);p.add_argument('--model',nargs='*');a=p.parse_args()
R=a.repo.resolve();B=a.models.resolve();C=a.controller.resolve()if a.controller else R/'erk-accuracy-high-order-long-adaptive'/'controller.py'
M,S,D,H=d.inputs(R,B);assert d.read(d.L/'design.json')==D and d.read(d.L/'input-hashes.json')==H
for v in (d.L/'PREDICTION-FREEZE.sha256').read_text().splitlines():
 sha,name=v.split();assert sha==d.digest(d.L/name)
PRED={z['id']:z['methods']for z in d.read(d.L/'predictions.json.gz')};PATH={z['id']:z['nodes']for z in d.read(d.L/'flow-paths.json.gz')}
assert len(PRED)==len(PATH)==len(M)
sp=importlib.util.spec_from_file_location('sealed_exact_controller',C);mod=importlib.util.module_from_spec(sp);sp.loader.exec_module(mod)
next_ticks,round_even,err2,sq=mod.next_ticks,mod.round_even,mod.err2,mod.sq
d.dump(d.L/'controller-source.json',{'controllerSHA256':d.digest(C)})
sp=importlib.util.spec_from_file_location('benign_reference_program',B/'program.py');v=importlib.util.module_from_spec(sp);sp.loader.exec_module(v);Program=v.Program
for x in (R/'erk-accuracy-canonical-conditioning-empirical',R/'erk-accuracy-scalar-minimax-profile',R/'erk-accuracy-external-exact-high-orders'):
 sys.path.insert(0,str(x))
from catalog import catalog
ctx.prec=d.FORMAL_BITS;T,HH=catalog(R);assert d.read(d.L/'catalog-source-hashes.json')==HH

def rn(x,q):
 with G.context(precision=q):return Q(G.mpfr(Q(x)))
def round_table(z,q):
 A,b=z['table'];U={}
 def r(x,i,j):
  if z['kind']=='rational':return rn(x,q)
  if z['kind']=='algebra':return z['ring'].dyadic_round(x,q)
  l,h=(rn(v,q)for v in x)
  if l==h:return l
  assert (i,j)==(11,10)and l<=0<=h and max(abs(l),abs(h))<Q(1,10**190)
  U[i,j]=max(abs(l),abs(h));return Q(0)
 return (tuple(tuple(r(v,i,j)for j,v in enumerate(row))for i,row in enumerate(A)),
        tuple(r(v,len(b),j)for j,v in enumerate(b))),U
TABLE={k:{q:round_table(T[k],q)for q in (d.BITS,d.CHECK_BITS)}for k in d.METHODS}
def maxabs(x):return max(map(abs,x))
def finite_guard(x):return all(G.is_finite(v)for v in x)and maxabs(x)<=2**128
class Stop(Exception):pass
class Solver:
 def __init__(self,P,k,q):
  self.P=P;self.pd=P.d;self.q=q;self.s=S[k]['usedStages'];self.calls=0;self.marginChecks=0;self.minMarginLog2=None;self.tapFailures=0
  (A,b),U=TABLE[k][q];assert 1+max(i for i,v in enumerate(b)if v)==self.s
  if U:assert set(U)=={(11,10)}
  self.B=Q(U[11,10])if U else None
  with G.context(precision=q):
   self.f=P.evaluator(G.mpfr);self.zero=G.mpfr(0);self.one=G.mpfr(1)
   self.A=tuple(tuple((j,G.mpfr(v))for j,v in enumerate(row)if v)for row in A[:self.s])
   self.b=tuple((j,G.mpfr(v))for j,v in enumerate(b[:self.s])if v)
 def margin(self,v,b):
  if not b:self.marginChecks+=1;return True
  if not v:return False
  v0=Q(v);GAP=min(v0-Q(G.next_below(v)),Q(G.next_above(v))-v0)
  if not 2*b<GAP:return False
  self.marginChecks+=1;z=float(G.log2(G.mpfr(GAP/(2*b))))
  self.minMarginLog2=z if self.minMarginLog2 is None else min(z,self.minMarginLog2);return True
 def step(self,y,h,k0=None):
  assert G.get_context().precision==self.q
  N=len(y);F=G.mpfr;K=[]
  def combine(row):
   z=[self.zero]*N
   for j,w in row:
    for l,x in enumerate(K[j]):z[l]+=w*x
   return z
  def check(x):
   if not finite_guard(x):raise Stop('emergency-magnitude-guard')
   if not self.P.guard(x[:-1]):raise Stop('strict-model-guard')
  try:
   for i,row in enumerate(self.A):
    if i==0 and k0 is not None:K.append(k0);continue
    z=combine(row);Y=tuple(x+h*v for x,v in zip(y,z))
    check(Y)
    if self.B is not None and i==11:
     assert all(j<10 for j,w in row)
     for l,(v,g)in enumerate(zip(z,K[10])):
      b=Q(F(self.B*abs(Q(g))))
      ok=self.margin(v,b)if v else self.margin(y[l],Q(F(abs(Q(h))*b)))
      if not ok:self.tapFailures+=1;raise Stop('unresolved-tiny-tap')
    self.calls+=1;x=(*self.f(Y[-1],Y[:-1]),self.one)
    if not finite_guard(x):raise Stop('emergency-slope-guard')
    K.append(x)
   delta=tuple(h*v for v in combine(self.b));x=tuple(u+v for u,v in zip(y,delta));check(x)
   return None,x,delta,K[0]
  except Stop as e:return str(e),None,None,K[0]if K else None
  except (ValueError,ArithmeticError,OverflowError,ZeroDivisionError):return 'numeric-domain-exception',None,None,K[0]if K else None

def diff(a,b):return tuple(Q(x)-Q(z)for x,z in zip(a,b))
def rms(v,pd):
 with G.context(precision=128):return float(G.sqrt(G.mpfr(sq(v,pd))))
def errorinterval(v,pd,rad):
 r=sq(v,pd)
 with G.context(precision=128,round=G.RoundDown):lo=Q(G.sqrt(G.mpfr(r)))
 with G.context(precision=128,round=G.RoundUp):hi=Q(G.sqrt(G.mpfr(r)))
 return [str(max(Q(0),lo-rad)),str(hi+rad)]
def run(P,m,k,e):
 q=d.BITS;s=S[k]['usedStages'];p=S[k]['order'];pd=P.d;tol2=Q(2)**(-2*e*(p+1));unit=Q(m['horizon'])/d.MESH_TICKS
 C=Counter(interior=0,fallback=0,accepted=0,rejectedEstimate=0,rejectedGuard=0,acceptedZeroEstimate=0)
 V=Solver(P,k,q);tick=0;h=d.MESH_TICKS//4;grid=[];first=None;costs=Counter();failures=Counter();status=None
 y0=tuple(map(Q,m['states'][0]))+(Q(0),)
 with G.context(precision=q):
  F=G.mpfr;y=tuple(map(F,y0));initError=float(maxabs(diff(y,y0)))
  while tick<d.MESH_TICKS:
   h=min(h,d.MESH_TICKS-tick);expected=3*s-1-int(first is not None);old=V.calls
   if old+expected>d.MAX_RHS:status='rhs-budget';break
   H=unit*h;g=F(H);h2=F(H/2);assert Q(g)==H and Q(h2)==H/2
   fail,A,du,k0=V.step(y,g,first)
   if fail is None:fail,B,db,_=V.step(y,h2,k0)
   if fail is None:fail,Z,dz,_=V.step(B,h2)
   cost=V.calls-old;assert cost<=expected
   if fail:
    C['rejectedGuard']+=1;costs['rejected']+=cost;costs['guardPartial']+=cost;failures[fail]+=1
    if fail=='unresolved-tiny-tap':status=fail;break
    if h==1:status='minimum-step-guard';break
    first=k0;h=min(h-1,max(1,round_even(Q(h,5))));continue
   assert cost==expected
   e2=err2(du,db,dz,p,pd);hn=next_ticks(h,e2,tol2,p,C)
   if e2<=tol2:
    C['accepted']+=1;C['acceptedZeroEstimate']+=not e2;costs['accepted']+=cost;grid.append(h);tick+=h;y=Z;first=None;h=hn
   else:
    C['rejectedEstimate']+=1;costs['rejected']+=cost;first=k0
    if h==1:status='minimum-step-estimate';break
    h=min(h-1,hn)
  status=status or'complete';assert(status=='complete')==(tick==d.MESH_TICKS)
  assert sum(grid)==tick and len(grid)==C['accepted'];assert V.calls==costs['accepted']+costs['rejected']<=d.MAX_RHS
  out={'method':k,'order':p,'normalizedToleranceExponent':e,'toleranceExponent':e*(p+1),'status':status,'acceptedTicks':grid,
       'completedTicks':tick,'rhsCalls':V.calls,'acceptedRHSCalls':costs['accepted'],'rejectedRHSCalls':costs['rejected'],'guardFailureRHSCalls':costs['guardPartial'],
       'counts':dict(C),'failureCounts':dict(failures),'marginChecks':V.marginChecks,'minMarginLog2':V.minMarginLog2,
       'tapFailures':V.tapFailures,'maxInitialRoundingDifference':initError}
  if status=='complete':
   Y=tuple(map(Q,y));truth=PATH[m['id']][-1];center=tuple(map(Q,truth['state']))+(Q(truth['time']),);rad=Q(truth['radiusUpper']);res=diff(Y,center)
   out.update(endpoint=list(map(str,Y)),physicalEndpointErrorRMS=rms(res,pd),actualEndpointErrorBounds=errorinterval(res,pd,rad),
            clockError=str(res[-1]),signedEndpointError=list(map(float,res[:-1])))
  return out
def replay(P,m,k,row):
 q=d.CHECK_BITS;V=Solver(P,k,q);unit=Q(m['horizon'])/d.MESH_TICKS;pd=P.d
 with G.context(precision=q):
  F=G.mpfr;y=tuple(F(Q(v))for v in (*m['states'][0],'0'))
  for h in row['acceptedTicks']:
   x=F(unit*h/2);assert Q(x)==unit*h/2
   fail,y1,_,_=V.step(y,x);assert fail is None,('q256 replay',m['id'],k,fail)
   fail,y,_,_=V.step(y1,x);assert fail is None
  e=maxabs(diff(y,row['endpoint']));scale=Q(1)+maxabs(map(Q,y));assert e<Q(1,10**42)*scale,(m['id'],k,float(e))
  return dict(method=k,e=row['normalizedToleranceExponent'],maxDifference=float(e),physicalRMSDifference=rms(diff(y,row['endpoint']),pd),
              ratioToActualError=rms(diff(y,row['endpoint']),pd)/row['physicalEndpointErrorRMS'],rhsCalls=V.calls,marginChecks=V.marginChecks,minMarginLog2=V.minMarginLog2)
out=[]
for m in M:
 mid=m['id']
 if a.model and mid not in a.model:continue
 now=time.monotonic();P=Program(m);rows=[];checks=[]
 for k in d.METHODS:
  z=[run(P,m,k,e)for e in d.K];rows+=z
  good=[r for r in z if r['status']=='complete']
  if good:checks.append(replay(P,m,k,good[-1]))
  print(mid,k,[(r['normalizedToleranceExponent'],r['status'],r['rhsCalls'])for r in z],round(time.monotonic()-now,2),'sec',flush=True)
 out.append({'id':mid,'rows':rows,'precisionChecks':checks});d.wr(d.L/'observations.json.gz',out)
print('DONE',sum(len(z['rows'])for z in out),d.digest(d.L/'observations.json.gz'),flush=True)
