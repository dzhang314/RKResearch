#!/usr/bin/env python3
"""Frozen existing analytic workload: analytic and real weighted signed tails."""
from pathlib import Path
import argparse,collections,gzip,hashlib,importlib.util,json,math,sys,time
import gmpy2 as G
from gmpy2 import mpq as Q
from flint import arb,arb_poly,arb_series,ctx

P=argparse.ArgumentParser();P.add_argument('--repo',required=True,type=Path);P.add_argument('--models',nargs='+');P.add_argument('--out',type=Path);P.add_argument('--pilot',action='store_true')
a=P.parse_args();R=a.repo.resolve();B=R/'erk-accuracy-analytic-nonpolynomial-holdout';ROOT=R/'erk-accuracy-signed-local-tail-certificate'
PIN={'erk-accuracy-signed-local-tail-certificate/signed_tail.py':'1c3e08ea0e8481d3481f4e56f741b305d34160af3d5c9b3a0648bdd1e097a74f',
    'erk-accuracy-analytic-nonpolynomial-holdout/catalog.json':'2a41e5636fb97476266b56f2abe85286ce8a364613aa733a355f18365ea2a2b6',
    'erk-accuracy-analytic-nonpolynomial-holdout/models.py':'23b4576f4a06105462977032ebd409b3f1094e4a7f107a7e0d9653bcbf5ac30a',
    'erk-accuracy-analytic-nonpolynomial-holdout/analytic_program.py':'39da6785f9e597f89eb4e341e11042f32a3101855b751dce6557f135f0fe803a',
    'erk-accuracy-analytic-nonpolynomial-holdout/references.json.gz':'62dca40ec0c9d9b9937db5cce6ddb66f1f972e9de74d9facda0dab774ae92dd0'}
for k,v in PIN.items():assert hashlib.sha256((R/k).read_bytes()).hexdigest()==v,k
sys.path.insert(0,str(ROOT));import signed_tail as S;S.configure(R)
sys.path.insert(0,str(B));import analytic_program as AP
assert Path(AP.__file__).resolve()==(B/'analytic_program.py').resolve()
assert Path(sys.modules['models'].__file__).resolve()==(B/'models.py').resolve()
import majorants as M
ctx.prec=448
cv=S.cv;hi=S.hi;lo=S.lo;up=S.up
MODELS=AP.read(B/'catalog.json');REF={x['id']:x for x in AP.read(B/'references.json.gz')};MS=S.MS
SUBSET=('Classical RK4','Dormand-Prince 5','Butcher 6','Butcher7','CV8','Sharp9','Feagin10','Feagin12-nearby')
assert set(SUBSET)<=set(MS)
DEPTH=(0,2,4,6);KINDS=('analytic','analyticGradient','real')
if a.models:
 assert set(a.models)<={m['id']for m in MODELS};MODELS=[m for m in MODELS if m['id']in a.models]
if a.pilot:
 MODELS=MODELS[:1];MS={k:MS[k]for k in SUBSET[:2]};SUBSET=SUBSET[:2]
NGRID=sorted({z['order']+d for z in MS.values()for d in DEPTH})

def poly_sum(A,X,d):
 return tuple(S.psum(a*v[k]for a,v in zip(A,X)if not a.is_zero())for k in range(d))
def evaluate(v,r):return tuple(x(cv(r))for x in v)
def bound(F,v,tail):
 x=S.nrm2(v);return S.halo(x,hi(cv(tail)/cv(F.d).sqrt()))
def serial_cert(c):
 if c is None:return None
 z={}
 for k,v in c.items():
  if isinstance(v,Q):
   z[k]=S.outward(v,True)
  else:z[k]=v
 return z
class Field:
 def __init__(self,m,y):
  self.key=m['id'];self.P=AP.Program(m);self.AP=AP;self.y=tuple(y);self.H=Q(m['h']);self.d=m['dimension']
  self.base=tuple(arb_poly([cv(x)])for x in y);self.time=arb_poly([0,cv(self.H)])
  self.series=tuple(arb_poly(list(v))for v in self.P.true_series(Q(0),y,self.H,max(NGRID)))
 def flow(self,N,MM):
  Y=tuple(p.truncate(N+1)for p in self.series);K=M.compose(self,self.time,Y,MM)
  Z=tuple(cv(self.H)*p.integral()for p in K)
  # The exact Taylor recurrence gives equality through N for displacement.
  assert all((q[k]-p[k]).contains(0)for p,q in zip(Y,Z)for k in range(1,N+1))
  return Y,K,Z
 def direct(self,A,b,h):
  K=[]
  for row in A:
   x=tuple(cv(y)+cv(h)*S.summ(a*v[k]for a,v in zip(row,K)if not a.is_zero())for k,y in enumerate(self.y))
   t=cv(h)*S.summ(row);v=self.P.ball(t,x);assert all(z.is_finite()for z in v);K.append(v)
  return tuple(cv(h)*S.summ(a*v[k]for a,v in zip(b,K)if not a.is_zero())for k in range(self.d))
 def stages(self,A,N):
  K=[];V=[]
  for row in A:
   X=tuple((cv(self.H)*p.left_shift(1)).truncate(N+1)for p in poly_sum(row,K,self.d))
   Y=tuple(a+b for a,b in zip(self.base,X));t=arb_poly([0,cv(self.H)*S.summ(row)])
   V.append((t,Y));K.append(M.compose(self,t,Y,N-1))
  return V
 def enrich(self,V,A,b,N,MM,p,flow):
  YK=[]
  for t,Y in V:
   Y=tuple(x.truncate(N+1)for x in Y);YK.append((t,Y,M.compose(self,t,Y,MM)))
  K=[z[2]for z in YK];Z=tuple(cv(self.H)*v.left_shift(1)for v in poly_sum(b,K,self.d))
  E=tuple(a-b for a,b in zip(Z,flow))
  assert all(z[k].contains(0)for z in E for k in range(p+1))
  E=tuple(arb_poly([arb(0)]*(p+1)+[v[k]for k in range(p+1,len(v))])for v in E)
  return YK,E

def safe(f,*args):
 try:return f(*args),None
 except M.Unresolved as e:return None,str(e)
 except (ValueError,ZeroDivisionError)as e:return None,'analytic_domain_or_numeric'
def tail(c,N,MM,r):
 return c['pert']*r**(N+2)+c['comp']*r**(MM+2)
def interval_compare(c,p,checks,name):
 checks[name+'Overlap']+=1;checks[name+'ContainsReference']+=int(S.interval_check(c,p))
def state_run(m,i,y,refs):
 F=Field(m,y);H=F.H;checks=collections.Counter()
 actualD={};trueD={}
 for div,ref in refs.items():
  rad=Q(ref['radiusUpper']);actualD[div]=tuple(S.abs_interval(Q(x)-z-rad,Q(x)-z+rad)for x,z in zip(ref['endpoint'],y))
  trueD[div]=S.nrm2(actualD[div])
 flow={};flowrows=[]
 for N in NGRID:
  MM=2*N+4;Y,K,Z=F.flow(N,MM)
  cert={};rec={'state':i,'N':N,'M':MM,'bounds':{}}
  for kind in KINDS:
   c,e=safe(M.cert_flow,F,F.time,Y,K,N,MM,kind);cert[kind]=c
   checks[kind+'FlowAttempts']+=1
   if c is None:rec[kind]={'status':e};continue
   checks[kind+'FlowCertified']+=1;rec[kind]=serial_cert(c);rec[kind]['status']='certified'
   for div in (1,2,4):
    r=Q(1,div);disp=bound(F,evaluate(Z,r),tail(c,N,MM,r))
    interval_compare(trueD[div],disp,checks,kind+'FlowDisplacement');rec['bounds'].setdefault(str(div),{})[kind]=S.pair(*disp)
  if cert['analytic']and cert['real']:
   rec['analyticOverRealFlowTail']=float(sum(cert['analytic'][x]for x in ('pert','comp'))/sum(cert['real'][x]for x in ('pert','comp')))
  if cert['analyticGradient']and cert['real']:
   rec['gradientOverRealFlowTail']=float(sum(cert['analyticGradient'][x]for x in ('pert','comp'))/sum(cert['real'][x]for x in ('pert','comp')))
  if cert['analyticGradient']and cert['analytic']:
   rec['gradientOverAnalyticFlowTail']=float(sum(cert['analyticGradient'][x]for x in ('pert','comp'))/sum(cert['analytic'][x]for x in ('pert','comp')))
  if cert['real']and cert['real']['gronwall']is not None:
   rec['gronwallOverWeighted']=float(cert['real']['gronwall']/cert['real']['U']);checks['gronwallFlowCertified']+=1
  flow[N]=(Z,cert);flowrows.append(rec)
 out=[]
 for name,meta in MS.items():
  p=meta['order'];A,b=S.TAB[name]
  RK={div:F.direct(A,b,H/div)for div in refs}
  ACT={div:S.nrm2(S.difference(RK[div],actualD[div]))for div in refs}
  assert all(v[0]>0 for v in ACT.values()),('unresolved archived error',m['id'],name,i)
  V=F.stages(A,p+max(DEPTH))if name in SUBSET else None
  records={div:[]for div in refs}
  for dep in DEPTH:
   N=p+dep;MM=2*N+4;Z,FC=flow[N];SC={};E=None
   if V is not None:
    K,E=F.enrich(V,A,b,N,MM,p,Z)
    for kind in KINDS:
     # If flow certificate is unavailable, the total signed bound is unresolved.
     if FC[kind]is None:SC[kind]=(None,'flow_unresolved');continue
     SC[kind]=safe(M.cert_stages,F,A,b,K,N,MM,kind)
   for div in refs:
    r=Q(1,div);rec={'depth':dep,'N':N,'M':MM}
    for kind in KINDS:
     c=FC[kind];tag=kind+'Direct';checks[tag+'Attempts']+=1
     if c is not None:
      checks[tag+'Certified']+=1
      q=bound(F,S.difference(RK[div],evaluate(Z,r)),tail(c,N,MM,r))
      interval_compare(ACT[div],q,checks,tag);rec[tag]=S.pair(*q)
     else:rec[tag]=None
     if V is not None:
      tag=kind+'Signed';checks[tag+'Attempts']+=1;s,why=SC[kind]
      if s is not None:
       checks[tag+'Certified']+=1
       q=bound(F,evaluate(E,r),tail(s,N,MM,r)+tail(c,N,MM,r))
       interval_compare(ACT[div],q,checks,tag);rec[tag]=S.pair(*q)
      else:rec[tag]=None;rec[tag+'Status']=why
    records[div].append(rec)
  for div in refs:out.append({'id':m['id'],'state':i,'div':div,'method':name,'order':p,'actual':S.pair(*ACT[div]),'signedSubset':V is not None,'depths':records[div]})
 return flowrows,out,checks
def quality(rows):
 ret={}
 for kind in KINDS:
  for typ in ('Direct','Signed'):
   name=kind+typ;subset=[r for r in rows if typ=='Direct'or r['signedSubset']]
   ret[name]={}
   for j,dep in enumerate(DEPTH):
    v=[r['depths'][j][name]for r in subset];w=[x for x in v if x is not None]
    ret[name][str(dep)]=[len(v),len(w),sum(x[0]is not None and x[0]>0 for x in w),
      sum(S.ok(x,Q(2))for x in w),sum(S.ok(x,Q(11,10))for x in w),sum(S.ok(x,Q(101,100))for x in w)]
 return ret
def canon(v):return (json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
def stats_flow(v):
 return {'count':len(v),'analyticCertified':sum(x['analytic']['status']=='certified'for x in v),
  'analyticGradientCertified':sum(x['analyticGradient']['status']=='certified'for x in v),
  'realCertified':sum(x['real']['status']=='certified'for x in v),
  'analyticOverReal':S.quant(x.get('analyticOverRealFlowTail')for x in v),
  'gradientOverReal':S.quant(x.get('gradientOverRealFlowTail')for x in v),
  'gradientOverAnalytic':S.quant(x.get('gradientOverAnalyticFlowTail')for x in v),
  'gronwallOverWeighted':S.quant(x.get('gronwallOverWeighted')for x in v),
  'analyticUnresolved':dict(collections.Counter(x['analytic']['status']for x in v if x['analytic']['status']!='certified')),
  'gradientUnresolved':dict(collections.Counter(x['analyticGradient']['status']for x in v if x['analyticGradient']['status']!='certified')),
  'realUnresolved':dict(collections.Counter(x['real']['status']for x in v if x['real']['status']!='certified'))}
START=time.monotonic();ROWS=[];FLOW=[];CHECK=collections.Counter();modelhash={}
for m in MODELS:
 ref={(x['state'],x['div']):x for x in REF[m['id']]['local']}
 sub=[];fr=[];ch=collections.Counter()
 for i,y in enumerate(m['states'][:1]if a.pilot else m['states']):
  z,w,c=state_run(m,i,tuple(map(Q,y)),{div:ref[i,div]for div in (1,2,4)})
  fr+=z;sub+=w;ch+=c
  print(m['id'],'state',i,'records',len(sub),'seconds',round(time.monotonic()-START,2),flush=True)
 data={'id':m['id'],'flows':fr,'records':sub}
 h=hashlib.sha256(canon(data)).hexdigest();modelhash[m['id']]=h
 print('model',json.dumps({'id':m['id'],'hash':h,'checks':dict(ch),'quality':quality(sub),'flow':stats_flow(fr)},sort_keys=True,separators=(',',':')),flush=True)
 ROWS+=sub;FLOW+=fr;CHECK+=ch
summary={'checks':dict(CHECK),'quality':quality(ROWS),'flow':stats_flow(FLOW),'modelHashes':modelhash,
         'rows':len(ROWS),'signedRows':sum(r['signedSubset']for r in ROWS),'NGRID':NGRID}
data={'pins':PIN,'summary':summary,'flows':FLOW,'records':ROWS};raw=canon(data)
print('summary',json.dumps(summary,sort_keys=True,separators=(',',':')),flush=True)
print('raw SHA256',hashlib.sha256(raw).hexdigest(),'bytes',len(raw),'compressed',len(gzip.compress(raw,mtime=0)),flush=True)
if a.out:
 with gzip.GzipFile(filename=str(a.out),mode='wb',mtime=0)as f:f.write(raw)
