#!/usr/bin/env python3
"""Conditional relevance of existing conditioning scores; no new ODE solves."""
from pathlib import Path
import argparse,collections as C,gzip,hashlib,itertools,json,math,sys,time
from fractions import Fraction as Q
import numpy as np
P=argparse.ArgumentParser();P.add_argument('--repo',required=True,type=Path);P.add_argument('--out',type=Path);P.add_argument('--expected',type=Path);P.add_argument('--verbose',action='store_true');P.add_argument('--protocols',nargs='+')
a=P.parse_args();R=a.repo.resolve()
sys.path.insert(0,str(R/'erk-accuracy-scorecard-revalidation'));import revalidate as S
S.configure(R)
BASE_SHA='f0b1a4ed18f4955ee36e38f42dd181649b8c041bdc9bae9a9df02a04231ec1be'
S.source('erk-accuracy-scorecard-revalidation/revalidate.py')
assert S.read('erk-accuracy-scorecard-revalidation/expected.json')['rawSHA256']==BASE_SHA
def dot(b,v):return sum((x*y for x,y in zip(b,v)),Q(0))
def mat(A,v):return tuple(dot(row,v)for row in A)
def comp(x,y):return (x>y)-(x<y)
def logs(x,y):return math.log2(float(x))-math.log2(float(y))if x>0 and y>0 else math.nan
def exact_profile(z,q):
 A,b=z['rounded'][str(q)];A=tuple(tuple(map(Q,row))for row in A);b=tuple(map(Q,b));c=tuple(sum(row,Q(0))for row in A)
 c2=tuple(x*x for x in c);c3=tuple(x*x*x for x in c);ac=mat(A,c)
 # Exact conventional coefficients of the represented-minus-intended
 # map through grade four; exact intended order >=4.
 w=((sum(b,Q(0))-1,),
    (dot(b,c)-Q(1,2),),
    (dot(b,ac)-Q(1,6),(dot(b,c2)-Q(1,3))/2),
    (dot(b,mat(A,ac))-Q(1,24),(dot(b,mat(A,c2))-Q(1,12))/2,
     dot(b,tuple(x*y for x,y in zip(c,ac)))-Q(1,8),(dot(b,c3)-Q(1,4))/6))
 v=tuple(tuple(x*2**q for x in row)for row in w);D=tuple(max(map(abs,row))for row in v)
 k=next(i+1 for i,x in enumerate(D)if x);assert 1<=k<=3
 return k,D,v
PROF={};counts=C.Counter()
for z in S.MEM:
 n=S.normalize_name(z['id'])
 if n in S.EXACT_ALIAS:continue
 assert S.MS[n]['order']>=4
 g={r['grade']:r for r in S.TREE[n]['raw']['grades']}
 for q in S.QS:
  k,D,v=exact_profile(S.FMT[z['id']],q);m=S.MS[n]['formats'][q]
  assert k==m['grade']and abs(float(D[k-1])/m['Dq']-1)<1e-12,(n,q,k,m['grade'],D[k-1],m['Dq'])
  assert float(D[k-1])>0 and all(D[j]==0 for j in range(k-1))
  Pk=S.mid(g[k+1]['conventionalGradientMax'])
  E=Q(S.CND[n]['format'][str(q)]['K0Squared'])
  PROF[n,q]={'k':k,'D':D,'signed':v,'K0Squared':E,'Cnext':Pk}
  counts[str(k)]+=1
assert len(PROF)==51*3
COEFF=('Cp','W1','D1max','b1','b2','K0','Cnext','Dnext')
ARITH=('Cp','W1','D1max','b1','b2')
def feat(n,q,f):
 if f=='Cnext':return PROF[n,q]['Cnext']
 if f=='Dnext':
  z=PROF[n,q];return z['D'][z['k']]
 return S.score(S.MS[n],q,f)
from functools import cache
@cache
def prediction(n,m,q,ch):
 z=PROF[n,q];w=PROF[m,q];k=z['k'];l=w['k']
 if ch=='coefficient':
  if k!=l:return None
  a,b=z['D'][k-1],w['D'][l-1]
  x=logs(a,b);tie=a==b
  later=comp(z['D'][k:],w['D'][l:])
  features=COEFF
 else:
  x=logs(S.MS[n]['formats'][q]['K0'],S.MS[m]['formats'][q]['K0'])
  tie=z['K0Squared']==w['K0Squared'];later=0;features=ARITH
 X=[];r=[]
 for f in features:
  a,b=feat(n,q,f),feat(m,q,f);X.append(logs(a,b));r.append(comp(a,b))
 if tie:x=0.
 # Exact factor-two test for base leakage and squared K0.
 if ch=='coefficient':
  a,b=z['D'][k-1],w['D'][l-1];near=a<=2*b and b<=2*a
 else:
  a,b=z['K0Squared'],w['K0Squared'];near=a<=4*b and b<=4*a
 return x,tie,near,k if ch=='coefficient'else 0,X,r,later

class PairData:
 def __init__(self,rows,keys,features):
  self.keys=keys;self.names=features;self.K=len(features)
  self.leaf=np.asarray([r[0]for r in rows],dtype=int)
  self.y=np.asarray([r[1]for r in rows]);self.x=np.asarray([r[2]for r in rows]);self.grade=np.asarray([r[3]for r in rows],dtype=int)
  self.tie=np.asarray([r[4]for r in rows],bool);self.near=np.asarray([r[5]for r in rows],bool);self.pos=np.asarray([r[6]for r in rows],bool)
  self.z=np.asarray([r[7]for r in rows]);self.r=np.asarray([r[8]for r in rows]);self.lex=np.asarray([r[9]for r in rows])
  self.fmt=np.asarray([r[10]for r in rows],dtype=int)
  self.published=np.asarray([r[11]for r in rows],bool)
  self.order=np.asarray([keys[i][4]for i in self.leaf],dtype=int)
  self.all=np.ones(len(rows),bool)
 def groups(self,mask,values):
  i=self.leaf[mask];n=np.bincount(i,minlength=len(self.keys));k=np.flatnonzero(n)
  if not len(k):return None
  X=np.column_stack([np.bincount(i,weights=v[mask],minlength=len(self.keys))[k]/n[k]for v in values])
  T=S.Index([self.keys[j]for j in k]);return T,X,n[k]
 def rankstats(self,mask,coef=False):
  mask=mask&(self.y!=0)
  if not np.any(mask):return None
  y=np.sign(self.y)
  rr=[np.sign(self.x),*self.r.T]
  names=['base',*self.names]
  if coef:
   rr.extend((self.lex,np.where(self.tie,self.lex,np.sign(self.x))))
   names.extend(('laterLexThrough4','baseThenLexThrough4'))
  G=self.groups(mask,[(1+y*r)/2 for r in rr]);T,V,n=G
  i,w=T.weights(T.all);v=w@V
  return {'rankPairs':int(n.sum()),'groups':len(n),'domains':len(set(T.domain)),'families':len(T.families(T.all)),
    'models':len(set(T.model)),'rank':{k:float(v[j])for j,k in enumerate(names)}}
 def moments(self,mask,j):
  z=self.z[:,j];m=mask&np.isfinite(z)
  if not np.any(m):return None
  x,y=self.x,self.y
  G=self.groups(m,[y*y,x*x,z*z,x*y,y*z,x*z]);T,V,n=G
  return MomentTable(T,V,n,self.names[j],int(np.sum(mask)),int(np.sum(m)))

def build(meta,cases):
 channels={ch:[]for ch in ('coefficient','arithmetic','oracleArithmetic','storedArithmetic','oracleStored')}
 keys={ch:{}for ch in channels};skips={ch:C.Counter()for ch in channels}
 for (mid,state,h,q),v in sorted(cases.items()):
  orders=C.defaultdict(list)
  for k,x in v.items():orders[S.MS[k]['order']].append(k)
  for p,ks in orders.items():
   for n,m in itertools.combinations(sorted(ks),2):
    M,N=S.MS[n],S.MS[m]
    if M['family']==N['family']:continue
    x,y=v[n],v[m];key=S.weight_keys(meta[mid],M,N,p);pos=M['positive']and N['positive']
    for ch in channels:
     if ch not in x or ch not in y:continue
     skips[ch]['attempt']+=1
     if not (S.good(x[ch])and S.good(y[ch])and x[ch]>0 and y[ch]>0):skips[ch]['nonpositiveOrMissing']+=1;continue
     pred=prediction(n,m,q,ch)
     if pred is None:skips[ch]['unequalLeadingGrade']+=1;continue
     B,t,nr,k,V,rank,lex=pred
     assert math.isfinite(B)
     K=keys[ch];i=K.setdefault(key,len(K))
     channels[ch].append((i,logs(x[ch],y[ch]),B,k,t,nr,pos,V,rank,lex,q,M['group']!='exact-nearby'and N['group']!='exact-nearby'))
 out={}
 for ch,z in channels.items():
  if not z:continue
  out[ch]=(PairData(z,list(keys[ch]),COEFF if ch=='coefficient'else ARITH),dict(skips[ch]))
 return out

def loss(M,a,b):
 yy,xx,zz,xy,yz,xz=M
 v=yy+a*a*xx+b*b*zz-2*a*xy-2*b*yz+2*a*b*xz
 assert v>=-1e-10*(1+abs(yy)+abs(a*a*xx)+abs(b*b*zz))
 return max(0.,float(v))
def fit(M):
 yy,xx,zz,xy,yz,xz=M
 alpha=max(0.,xy/xx)if xx>0 else 0.
 uncon=(yz-xz)/zz if zz>0 else 0.;beta=max(0.,uncon)
 cand=[(alpha,0.),(0.,max(0.,yz/zz)if zz>0 else 0.),(0.,0.)]
 det=xx*zz-xz*xz
 if xx>0 and zz>0 and det>32*np.finfo(float).eps*xx*zz:
  a=(xy*zz-yz*xz)/det;b=(yz*xx-xy*xz)/det
  if a>=0 and b>=0:cand.append((a,b))
 a,b=min(cand,key=lambda z:loss(M,*z))
 return alpha,beta,float(a),float(b),float(uncon)
def qstat(x):
 if not x:return None
 v=np.asarray(x,float)
 return {'n':len(v),'min':float(v.min()),'median':float(np.median(v)),'max':float(v.max()),
    'positiveFraction':float(np.mean(v>0))}
class MomentTable:
 def __init__(self,T,V,n,name,planned,used):
  self.T=T;self.V=V;self.n=n;self.name=name;self.planned=planned;self.used=used
 def data(self,mask):
  i,w=self.T.weights(mask)
  return w@self.V[i]if len(i)else None
 def cold(self,kind,training=None,holdOrder=False):
  T=self.T;U=self if training is None else training;V=U.T
  z=getattr(T,kind);w=getattr(V,kind);groups=sorted(set(z));folds=[]
  orders=sorted(set(T.order))if holdOrder else [None]
  for p in orders:
   for H in groups:
    held=z==H
    if p is not None:held=held&(T.order==p)
    if not np.any(held):continue
    structs=set(T.structure[held]);base=(w!=H)&~np.isin(V.structure,list(structs))
    if training is not None:base=base&~np.isin(V.model,list(set(T.model[held])))
    if p is not None:base=base&(V.order!=p)
    for f in T.families(held):
     train=base&~V.fam(f);test=held&T.fam(f)
     M=U.data(train);N=self.data(test)
     if M is None or N is None or N[0]<=0:continue
     alpha,beta,ab,bb,unc=fit(M)
     L=(float(N[0]),loss(N,1,0),loss(N,alpha,0),loss(N,1,beta),loss(N,ab,bb))
     folds.append((H if p is None else (p,H),f,L,alpha,beta,ab,bb,unc))
  if not folds:return None
  by=C.defaultdict(list)
  for f in folds:by[f[0]].append(f)
  if holdOrder:
   # Equal orders first, then held domains/sources, then held families.
   bo=C.defaultdict(list)
   for k,v in by.items():bo[k[0]].append(np.mean([f[2]for f in v],axis=0))
   L=np.mean([np.mean(v,axis=0)for v in bo.values()],axis=0)
  else:L=np.mean([np.mean([f[2]for f in v],axis=0)for v in by.values()],axis=0)
  den,base,cal,add,both=L
  # The proper incremental comparison controls for simple slope calibration.
  rel1=1-add/base if base else None;rel2=1-both/cal if cal else None
  fixed=[1-f[2][3]/f[2][1]for f in folds if f[2][1]>0]
  calibrated=[1-f[2][4]/f[2][2]for f in folds if f[2][2]>0]
  return {'folds':len(folds),'groups':len(by),
    'skill':{'base':float(1-base/den),'baseCalibrated':float(1-cal/den),'addFixedBase':float(1-add/den),'addCalibratedBase':float(1-both/den)},
    'relativeResidualImprovement':{'fixedBase':float(rel1)if rel1 is not None else None,'calibratedBase':float(rel2)if rel2 is not None else None},
    'foldImprovement':{'fixedBase':qstat(fixed),'calibratedBase':qstat(calibrated)},
    'fit':{'alpha':qstat([f[3]for f in folds]),'betaFixed':qstat([f[4]for f in folds]),
      'alphaJoint':qstat([f[5]for f in folds]),'betaJoint':qstat([f[6]for f in folds]),
      'rawBetaFixed':qstat([f[7]for f in folds])}}
 def report(self):
  T=self.T;M=self.data(T.all);alpha,beta,a,b,raw=fit(M)
  return {'eligiblePairs':self.used,'plannedPairs':self.planned,'coverage':self.used/self.planned,
    'leafGroups':len(self.n),'domains':len(set(T.domain)),'families':len(T.families(T.all)),
    'inSampleDiagnostic':{'alpha':alpha,'betaFixed':beta,'jointAlpha':a,'jointBeta':b,'rawBetaFixed':raw},
    'heldDomainFamily':self.cold('domain'),'heldSourceFamily':self.cold('source')}
def analyze_channel(P,ch,skips):
 coef=ch=='coefficient';out={'pairs':len(P.y),'attempts':skips,'subsets':{}}
 subsets={'all':P.all,'factorTwoBase':P.near,'nonnegativeWeights':P.pos,'publishedOnly':P.published}
 if coef:
  for k in (1,2,3):subsets[f'leadingGrade{k}']=P.grade==k
 out['exactBaseTies']={'pairs':int(np.sum(P.tie)),'rank':P.rankstats(P.tie,coef)}
 for label,mask in subsets.items():
  if not np.any(mask):continue
  o={'pairs':int(np.sum(mask)),'rank':P.rankstats(mask,coef),'features':{}}
  for j,f in enumerate(P.names):
   M=P.moments(mask,j)
   if M:o['features'][f]=M.report()
  out['subsets'][label]=o
 out['strata']={}
 # Secondary sensitivity analyses by precision and order, no selection.
 for tag,k,d in [('order',P.order,sorted(set(P.order))),('format',P.fmt,sorted(set(P.fmt)))]:
  for v in d:
   mask=k==v
   o={'pairs':int(np.sum(mask)),'features':{}}
   for j,f in enumerate(P.names):
    M=P.moments(mask,j)
    if M:o['features'][f]={'coverage':M.used/M.planned,'heldDomainFamily':compact_cold(M.cold('domain')),'heldSourceFamily':compact_cold(M.cold('source'))}
   out['strata'][tag+str(v)]=o
 out['heldOrderToo']={}
 for j,f in enumerate(P.names):
  M=P.moments(P.all,j)
  out['heldOrderToo'][f]={'heldDomainFamily':compact_cold(M.cold('domain',holdOrder=True)),'heldSourceFamily':compact_cold(M.cold('source',holdOrder=True))}
 return out

def compact_cold(a):
 if a is None:return None
 return {k:a[k]for k in ('folds','groups','skill','relativeResidualImprovement','foldImprovement','fit')}

def polynomial(A,b):
 b=tuple(map(Q,b));A=tuple(tuple(map(Q,v))for v in A);e=(Q(1),)*len(b);R=[Q(1)]
 for _ in range(len(b)):
  R.append(dot(b,e));e=mat(A,e)
 assert not any(e)
 return tuple(R)
def horner(P,z):
 s=Q(0)
 for a in reversed(P):s=s*z+a
 return s
def tie_witnesses():
 # Coefficients through grade three of the intended polynomial follow
 # from exact order. Exact rational intended polynomials also permit a
 # finite signed comparison at two practical negative real arguments.
 exact={};rounded={};near=[];neg=[]
 for z in S.MEM:
  n=S.normalize_name(z['id'])
  if n in S.EXACT_ALIAS:continue
  F=S.FMT[z['id']]
  try:exact[n]=polynomial(*F['intervals'])
  except(TypeError,ValueError):continue
  for q in S.QS:rounded[n,q]=polynomial(*F['rounded'][str(q)])
 for q in S.QS:
  for n,m in itertools.combinations(sorted(S.MS),2):
   if S.MS[n]['order']!=S.MS[m]['order']or S.MS[n]['family']==S.MS[m]['family']:continue
   a,b=PROF[n,q],PROF[m,q];k=a['k']
   if b['k']!=k or k>2 or a['D'][k-1]!=b['D'][k-1]:continue
   a0,b0=a['signed'][k-1][0],b['signed'][k-1][0];a1,b1=a['signed'][k][0],b['signed'][k][0]
   d=2*(a0*a1-b0*b1)
   if d:
    near.append({'methods':[n,m],'q':q,'order':S.MS[n]['order'],'grade':k,'leadingScaled':[str(a0),str(b0)],'nextChainScaled':[str(a1),str(b1)],'linearDifferenceSquaredScaled':str(d)})
   if n not in exact or m not in exact:continue
   Z=[]
   for j in (10,8,6,5,4,3,2,1,0,-1):
    z=-Q(2)**(-j);p0,p1=horner(exact[n],z),horner(exact[m],z)
    r0,r1=horner(rounded[n,q],z),horner(rounded[m,q],z)
    if max(map(abs,(p0,p1,r0,r1)))>1:continue
    d0,d1=abs(r0-p0),abs(r1-p1)
    if min(d0,d1)==0 or d0==d1:continue
    Z.append((j,comp(d0,d1),d0,d1,p0,p1,r0,r1))
   if Z and len({x[1]for x in Z})>1:
    x=Z[0];y=next(t for t in Z if t[1]!=x[1])
    neg.append({'methods':[n,m],'q':q,'order':S.MS[n]['order'],'grade':k,
     'leadingScaled':[str(a0),str(b0)],'nextMaxScaled':[str(a['D'][k]),str(b['D'][k])],
     'positiveWeights':S.MS[n]['positive']and S.MS[m]['positive'],
     'points':[{'z':str(-Q(2)**(-r[0])),'rank':r[1],'errorRatio':str(r[2]/r[3]),
      'errors':list(map(str,r[2:4])),'exactR':list(map(str,r[4:6])),'roundedR':list(map(str,r[6:8]))}for r in (x,y)]})
 assert len(exact)==30 and len(near)==61 and len(neg)==9
 z=next(x for x in near if x['methods']==['Butcher 5','Dormand-Prince 65 (5)']and x['q']==11)
 assert z['linearDifferenceSquaredScaled']=='26353/32768'
 z=next(x for x in neg if x['methods']==['Dormand-Prince 65 (5)','Verner 65 (5)']and x['q']==53)
 a,b=z['points'];assert z['positiveWeights'] and a['z']=='-1/1024'and b['z']=='-2'and Q(a['errorRatio'])<1 and Q(b['errorRatio'])>8
 return {'rationalIntendedCount':len(exact),'oppositeSignNearZero':near,'negativeStableStepReversals':neg}

def transport(source,target):
 # Broad medians and matched local data have distinct observation
 # protocols. This tests transport, not a pooled or prospective fit.
 out={}
 for ch in ('coefficient','arithmetic'):
  P=source[ch][0];T=target[ch][0];common=sorted(set(P.order)&set(T.order))
  Z={}
  for label,pm,qm in [('allOrders',P.all,T.all),('commonOrders',np.isin(P.order,common),np.isin(T.order,common))]:
   U={}
   for j,f in enumerate(P.names):
    a=P.moments(pm,j);b=T.moments(qm,j)
    if a and b:U[f]={'heldDomainFamily':compact_cold(b.cold('domain',training=a)),'heldSourceFamily':compact_cold(b.cold('source',training=a))}
   Z[label]=U
  out[ch]={'commonOrders':list(map(int,common)),'results':Z}
 return out

OUT={};PANELS={};st=time.monotonic()
for label,loader in [('broadMedian',S.broad),('laterMatched',S.detailed),('stateEnsembleRMS',S.ensemble)]:
 if a.protocols and label not in a.protocols:continue
 meta,cases,co=loader();B=build(meta,cases);PANELS[label]=B;result={}
 for name,(p,sk)in B.items():
  if name in ('storedArithmetic','oracleStored'):continue # deliberately excluded from increment relevance
  q=analyze_channel(p,name,sk);result[name]=q
  ss=q['subsets']['all']
  print(label,name,'pairs',ss['pairs'],'seconds',round(time.monotonic()-st,2),
   'heldDomainResidual',json.dumps({f:v['heldDomainFamily']['relativeResidualImprovement']if v['heldDomainFamily']else None for f,v in ss['features'].items()},sort_keys=True),flush=True)
 OUT[label]={'formulations':len(meta),'analysis':result}
TRANSFER={}
for x,y in [('broadMedian','laterMatched'),('laterMatched','broadMedian')]:
 if x in PANELS and y in PANELS:TRANSFER[x+'To'+y]=transport(PANELS[x],PANELS[y])
X={'exactTieWitnesses':tie_witnesses(),'protocolTransfer':TRANSFER,'priorRawSHA256':BASE_SHA,'inputSHA256':S.PIN,'exactProfileChecks':len(PROF),'leadingGradeCounts':dict(counts),'protocols':OUT,
 'scope':'Conditional diagnostics only; same archived data and independent group folds; one or two monotone log coefficients fitted on training groups; compare against proper baseline calibration, not a new score recommendation.'}
raw=S.canon(X)
print('PINS',json.dumps(S.PIN,sort_keys=True,separators=(',',':')),flush=True)
if a.verbose:print('SUMMARY',raw.decode().strip(),flush=True)
print('raw SHA256',hashlib.sha256(raw).hexdigest(),'bytes',len(raw),'compressed',len(gzip.compress(raw,mtime=0)),flush=True)
if a.expected:
 e=json.loads(a.expected.read_text());assert e['rawSHA256']==hashlib.sha256(raw).hexdigest()and e['inputSHA256']==S.PIN
if a.out:
 with gzip.GzipFile(filename=str(a.out),mode='wb',mtime=0)as f:f.write(raw)
