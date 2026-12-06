#!/usr/bin/env python3
"""Frozen scorecard revalidation from existing archives; no ODE evaluation."""
from pathlib import Path
import argparse,collections as C,gzip,hashlib,itertools,json,math,runpy,sys,time
from fractions import Fraction as Q
import numpy as np
from functools import cache

R=None;PIN={};MS={}
def source(s):
 p=R/s;PIN[str(p.relative_to(R))]=hashlib.sha256(p.read_bytes()).hexdigest();return p
def read(s):
 p=source(s);return json.load(gzip.open(p,'rt')if p.suffix=='.gz'else p.open())
def canon(x):return (json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
D='erk-accuracy-memory-electrodiffusion-holdout/'
ALIAS={'Classical RK4':'RK4','Three-eighths RK4':'3/8','classical':'RK4','three-eighths':'3/8'}
EXACT_ALIAS={'HeHuangQD4':'RK4'}
def mid(v):
 l,u=map(Q,v);assert 0<l<=u and u-l<=u*Q(1,10**12)
 return float((l+u)/2)
NORMS=tuple(x+y for x in ('conventional','relative')for y in ('L1','L2','Linf'))
COND=('K0','b1','b2','W1','D1max','Cp')
LEAK=('Dq','Cp','b1','K0')
TR=tuple(NORMS)
CHAIN=('chain',)+TR
QS=(11,24,53)
def configure(repo):
 global R,PIN,MS,MEM,FMT,CND,TREE
 R=Path(repo).resolve();PIN={}
 MEM=read(D+'methods.json');FMT={x['id']:x for x in read(D+'format-tables.json.gz')}
 CND=read('erk-accuracy-canonical-conditioning-empirical/conditioning-scores.json.gz')
 TREE=read('erk-accuracy-tree-conditioning-empirical/cq-scores.json.gz')
 assert CND['HeHuangQD4']['literalTableauHash']==CND['RK4']['literalTableauHash']
 MS={}
 for z in MEM:
  k=ALIAS.get(z['id'],z['id'])
  if k in EXACT_ALIAS:continue
  c=CND[k];t=TREE[k];assert c['literalTableauHash']==t['literalTableauHash'] and z['order']==c['order']==t['order']
  m={'order':z['order'],'family':z['family'],'sourceFamily':z['sourceFamily'],'group':c['group'],
     'hash':c['literalTableauHash'],'linearOrder':z['linearOrder'],'chain':z['chainRelative'],
     'positive':all(Q(w)>=0 for w in FMT[z['id']]['rounded']['53'][1]),'formats':{}}
  for prefix in ('relative','conventional'):
   for name,v in z[prefix+'Norms'].items():m[prefix+name]=float(v)
  m.update(W1=mid(c['raw']['W1']),D1max=mid(c['raw']['D1max']),Cp=mid(t['raw']['fullCp']))
  for q in QS:
   w=z['format'][str(q)];r=c['format'][str(q)]
   b1=float(Q(r['sumAbsB']));b2=math.sqrt(float(Q(r['storeEnergySquared'])))
   assert abs(math.sqrt(float(Q(r['K0Squared'])))/w['K0']-1)<1e-11
   assert abs(b1-float(sum(abs(Q(x))for x in FMT[z['id']]['rounded'][str(q)][1])))<1e-13*(1+b1)
   m['formats'][q]={'K0':w['K0'],'b1':b1,'b2':b2,'Dq':w['leadingMagnitude'],'grade':w['leadingGrade']}
  assert all(m[x]>0 for x in NORMS+('W1','D1max','Cp','chain'))
  MS[k]=m
 assert len(MS)==51 and len({v['hash']for v in MS.values()})==51

 predpair.cache_clear()

def normalize_name(k):return ALIAS.get(k,k)
def model_meta(m,src):
 tags=set(m.get('tags',[]))
 affine=('affine'in tags or 'linear'in tags)and 'autonomous'in tags and 'nonautonomous'not in tags
 return {'id':m['id'],'domain':m.get('broad_domain',m.get('domain','unspecified')),
    'subtype':m.get('subtype',m.get('domain','unspecified')),
    'structure':m.get('duplicate_group',m['id']),'source':src,'affine':bool(affine)}
def add_meta(meta,z,src):
 for m in z:
  x=model_meta(m,src);k=x['id']
  if k in meta:assert meta[k]==x
  meta[k]=x
def add_cell(cases,key,name,vals,counts):
 k=normalize_name(name)
 if k in EXACT_ALIAS:counts['exactAliasRowsExcluded']+=1;return
 if k not in MS:counts['outOfCatalogRowsExcluded']+=1;return
 b=cases.setdefault(key,{})
 assert k not in b,('duplicate observation',key,k)
 b[k]=vals;counts['methodCells']+=1

def broad():
 meta={};cases={};co=C.Counter()
 Atlas='erk-accuracy-measures-application-atlas/';Earth='erk-accuracy-measures-earth-applications/'
 cats=read(Atlas+'catalog.json')
 source(Earth+'earth_atlas.py');source(Earth+'spatial_atmosphere.py')
 sys.path.insert(0,str(R/Earth));sp=runpy.run_path(str(R/Earth/'spatial_atmosphere.py'),run_name='metadata_only')['S'];sys.path.pop(0)
 ea=read('erk-accuracy-measures-structure-census/earth-manifest.json.gz')
 for src,z,f in [('atlas',cats,Atlas+'aggregates.json.gz'),('earth',ea,Earth+'earth-aggregates.json.gz'),('spatial',sp,Earth+'spatial-aggregates.json.gz')]:
  z=[m for m in z if m['id']not in ('goodwin-wage-employment','ramanless-lossy-dimer')]
  add_meta(meta,z,src);ids={m['id']for m in z}
  for mid,k,q,n,T,Cf,I,A,U in read(f)['data']:
   if mid not in ids:co['declaredAliasRowsExcluded']+=1;continue
   if q not in QS:continue
   add_cell(cases,(mid,0,0,q),k,{'trunc':T,'coefficient':Cf,'arithmetic':A},co)
 assert len(meta)==74
 return meta,cases,co

def detailed():
 meta={};cases={};co=C.Counter()
 G='erk-accuracy-geometric-continuum-holdout/';E='erk-accuracy-external-exact-high-orders/'
 H='erk-accuracy-high-dimensional-holdout/'
 add_meta(meta,read(G+'models.json'),'geometric+external')
 add_meta(meta,read(H+'catalog.json'),'high-dimensional')
 add_meta(meta,read(D+'catalog.json'),'memory-electrodiffusion')
 # Validate that the appended external formulas used exactly the earlier
 # model/reference/step/observation protocol before joining them.
 ex=read(E+'design.json')
 for k in ('models.json','references.json.gz','observations.json.gz'):
  assert hashlib.sha256(source(G+k).read_bytes()).hexdigest()==ex['priorHashes'][k]
 for root,keyfmt in [(G,'format'),(E,'format'),(D,'formats')]:
  obs=read(root+('local-observations.json.gz'if root==D else 'observations.json.gz'))
  for block in obs:
   mid=block['id']
   for r in block['observations']:
    if r.get('intendedInvalidStages',0):co['invalidIntendedRows']+=1;continue
    for q,w in r[keyfmt].items():
     q=int(q)
     if q not in QS:continue
     if any(w.get('bad',[])):co['invalidFormatRows']+=1;continue
     add_cell(cases,(mid,r['state'],r['div']if root==D else r['step'],q),r['method'],
       {'trunc':r['truncation'],'coefficient':w['coefficient'],'arithmetic':w['arithmetic'],
        'oracleArithmetic':w.get('oracleArithmetic'),'storedArithmetic':w.get('storedArithmetic')},co)
 z=read(H+'local-observations.json.gz')
 assert z['columns']==['case','method','regime','divisor','bits','trunc','coeff','initial','arith','total','floor']
 for mid,k,i,d,q,T,Cf,I,A,U,floor in z['rows']:
  if q not in QS:continue
  if floor:co['unresolvedReferenceRows']+=1;continue
  add_cell(cases,(mid,i,d,q),k,{'trunc':T,'coefficient':Cf,'arithmetic':A},co)
 assert len(meta)==15
 return meta,cases,co

def ensemble():
 meta={};cases={};co=C.Counter();E='erk-accuracy-measures-earth-applications/'
 for src,f in [('discovery','roundoff-distributions.json.gz'),('gap-holdout','roundoff-gap-distributions.json.gz')]:
  d=read(E+f);add_meta(meta,d['models'],src)
  assert d['statistics'][0]=='rms'
  for mid,k,q,step,ch,allv,first,second in d['data']:
   if q not in QS:continue
   if ch not in ('fullIncrement','oracleIncrement','fullState','oracleState'):continue
   # Four channels share the same method/case, not four independent cases.
   kk=normalize_name(k)
   if kk not in MS:co['outOfCatalogRowsExcluded']+=1;continue
   b=cases.setdefault((mid,0,step,q),{}).setdefault(kk,{})
   name={'fullIncrement':'arithmetic','oracleIncrement':'oracleArithmetic','fullState':'storedArithmetic','oracleState':'oracleStored'}[ch]
   assert name not in b;b[name]=allv[0];co['methodChannelCells']+=1
 assert len(meta)==43
 return meta,cases,co

def good(v):return v is not None and math.isfinite(v)and v>=0
def sign(v):return (v>0)-(v<0)
def score(m,q,n):
 if n in m:return m[n]
 return m['formats'][q][n]
def signed_predict(a,b,q,n):
 x,y=score(a,q,n),score(b,q,n)
 if n=='Dq':
  g,h=a['formats'][q]['grade'],b['formats'][q]['grade']
  rank=sign(h-g)if g!=h else sign(x-y);mag=(math.log2(x)-math.log2(y))if g==h and x>0 and y>0 else None
 elif n=='chain':
  g,h=a['linearOrder'],b['linearOrder'];rank=sign(h-g)if g!=h else sign(x-y);mag=(math.log2(x)-math.log2(y))if g==h else None
 else:
  rank=sign(x-y);mag=(math.log2(x)-math.log2(y))if x>0 and y>0 else None
 return rank,mag
@cache
def predpair(k,l,q,n):return signed_predict(MS[k],MS[l],q,n)
def weight_keys(meta,m,n,p):
 # Repeated states, steps and formulas nested within a family-pair leaf.
 f,g=sorted((m['family'],n['family']))
 return (meta['domain'],meta['subtype'],meta['structure'],meta['id'],p,(f,g),meta['source'])

class Bucket:
 def __init__(self,n):
  self.n=n;self.attempt=0;self.valid=0;self.positive=0;self.logn=0;self.rankn=0
  self.A=0.;self.E=np.zeros(n);self.R=np.zeros(n)
 def add(self,target,pred):
  self.attempt+=1;x,y=target
  if not(good(x)and good(y)):return
  self.valid+=1;rr=sign(x-y)
  if rr:
   self.rankn+=1;self.R+=np.array([.5 if not r else float(r==rr)for r,v in pred])
  if x<=0 or y<=0:return
  self.positive+=1
  if any(v is None for r,v in pred):return
  z=(math.log2(x)-math.log2(y));self.logn+=1;self.A+=z*z;self.E+=(z-np.array([v for r,v in pred]))**2
 def data(self):
  return [self.attempt,self.valid,self.positive,self.logn,self.rankn,self.A,*self.E.tolist(),*self.R.tolist()]

class Cross:
 def __init__(self):
  self.n=0;self.A=np.zeros((3,3));self.rankN=np.zeros(3);self.R=np.zeros((3,3))
  self.logn=0;self.LogA=np.zeros((3,3));self.SSE=np.zeros((3,3));self.Res=np.zeros((3,3))
 def add(self,tr,le,ar,pred):
  if not all(good(x)and x>0 for z in (tr,le,ar)for x in z):return
  v=np.array([(math.log2(x)-math.log2(y))for x,y in (tr,le,ar)])
  self.n+=1;self.A+=np.outer(v,v)
  for j,w in enumerate(v):
   r=sign(float(w))
   if r:
    self.rankN[j]+=1;self.R[:,j]+=[.5 if not u else float(u==r)for u,mag in pred]
  if all(mag is not None for u,mag in pred):
   p=np.array([mag for u,mag in pred]);e=v-p;self.logn+=1;self.LogA+=np.outer(v,v)
   self.SSE+=(p[:,None]-v[None,:])**2;self.Res+=np.outer(e,e)

CHANNELS={'trunc':TR,'coefficient':LEAK,'arithmetic':COND,'oracleArithmetic':COND,'storedArithmetic':COND,'oracleStored':COND,'affineTrunc':CHAIN}
def make_pairs(meta,cases,protocol,filtering='all'):
 B={k:{}for k in CHANNELS};cross={}
 def accepted(k):
  m=MS[k]
  if filtering=='publishedOnly'and m['group']=='exact-nearby':return False
  if filtering=='positiveWeights'and not m['positive']:return False
  return True
 for (mid,i,h,q),v in sorted(cases.items()):
  z=meta[mid];orders=C.defaultdict(list)
  for k,r in v.items():
   if accepted(k):orders[MS[k]['order']].append(k)
  for p,ks in orders.items():
   for k,l in itertools.combinations(sorted(ks),2):
    m,n=MS[k],MS[l]
    if m['family']==n['family']:continue
    key=weight_keys(z,m,n,p)
    x,y=v[k],v[l]
    # Truncation is identical across q, never count its repeated format entries.
    for ch,names in CHANNELS.items():
     if ch in ('trunc','affineTrunc')and q!=53:continue
     if ch=='affineTrunc'and not z['affine']:continue
     c='trunc'if ch=='affineTrunc'else ch
     if c not in x or c not in y:continue
     if key not in B[ch]:B[ch][key]=Bucket(len(names))
     B[ch][key].add((x[c],y[c]),[predpair(k,l,q,s)for s in names])
    if all(c in x and c in y for c in ('trunc','coefficient','arithmetic')):
     if key not in cross:cross[key]=Cross()
     cross[key].add((x['trunc'],y['trunc']),(x['coefficient'],y['coefficient']),(x['arithmetic'],y['arithmetic']),
       [predpair(k,l,q,s)for s in ('relativeLinf','Dq','K0')])
 return B,cross

#!/usr/bin/env python3
"""Nested group reweighting and no-fit double-cold-start score selection."""
class Index:
 def __init__(self,keys):
  self.keys=keys;self.N=len(keys);self.ids=[];self.parents=[]
  for d in range(len(keys[0])):
   v={};ids=[]
   for k in keys:
    q=k[:d+1]
    if q not in v:v[q]=len(v)
    ids.append(v[q])
   x=np.array(ids,dtype=int);self.ids.append(x)
   if d:
    pa=np.empty(len(v),dtype=int)
    pa[x]=self.ids[d-1];self.parents.append(pa)
  self.domain=np.array([k[0]for k in keys],dtype=object)
  self.structure=np.array([k[2]for k in keys],dtype=object)
  self.model=np.array([k[3]for k in keys],dtype=object)
  self.order=np.array([k[4]for k in keys],dtype=int)
  self.f1=np.array([k[5][0]for k in keys],dtype=object);self.f2=np.array([k[5][1]for k in keys],dtype=object)
  self.source=np.array([k[6]for k in keys],dtype=object)
  self.all=np.ones(self.N,dtype=bool)
 def weights(self,mask):
  i=np.flatnonzero(mask)
  if not len(i):return i,np.empty(0)
  w=np.full(len(i),1/len(np.unique(self.ids[0][i])))
  for d in range(1,len(self.ids)):
   active=np.unique(self.ids[d][i]);parent=self.parents[d-1]
   count=np.bincount(parent[active],minlength=1+int(self.ids[d-1].max()))
   w/=count[self.ids[d-1][i]]
  assert abs(w.sum()-1)<1e-10
  return i,w
 def fam(self,f):return (self.f1==f)|(self.f2==f)
 def families(self,mask):return sorted(set(self.f1[mask])|set(self.f2[mask]))
class Table(Index):
 def __init__(self,B,names):
  self.names=tuple(names);self.K=len(names);keys=sorted(B)
  super().__init__(keys);A=np.array([B[k].data()for k in keys],float)
  self.attempt,self.valid,self.positive,self.logn,self.rankn,self.A=A[:,:6].T
  self.E=A[:,6:6+self.K];self.C=A[:,6+self.K:]
  self.am=np.divide(self.A,self.logn,out=np.zeros_like(self.A),where=self.logn>0)
  self.em=np.divide(self.E,self.logn[:,None],out=np.zeros_like(self.E),where=self.logn[:,None]>0)
  self.rm=np.divide(self.C,self.rankn[:,None],out=np.zeros_like(self.C),where=self.rankn[:,None]>0)
 def logs(self,mask):
  i,w=self.weights(mask&(self.logn>0))
  if not len(i):return None
  den=float(w@self.am[i]);err=w@self.em[i]
  if not den>0:return None
  return den,err
 def ranks(self,mask):
  i,w=self.weights(mask&(self.rankn>0))
  return w@self.rm[i]if len(i)else None
 def metric(self,mask):
  i,w=self.weights(mask)
  if not len(i):return None
  L=self.logs(mask);K=self.ranks(mask)
  den,err=L if L else (None,None)
  cov={k:float(w@(v[i]/self.attempt[i]))for k,v in [('valid',self.valid),('positive',self.positive),('log',self.logn),('rank',self.rankn)]}
  return {'groups':len(i),'logGroups':int(np.sum(mask&(self.logn>0))),'rankGroups':int(np.sum(mask&(self.rankn>0))),
      'domains':len(set(self.domain[i])),'models':len(set(self.model[i])),
      'families':len(self.families(mask)),'rows':int(np.sum(self.attempt[i])),
      'positivePairs':int(np.sum(self.positive[i])),'logPairs':int(np.sum(self.logn[i])),'coverage':cov,
      'scores':{n:{'skill':float(1-err[j]/den)if L else None,'rank':float(K[j])if K is not None else None}for j,n in enumerate(self.names)}}
 def summarize_groups(self,kind):
  if kind=='family':
   labels=self.families(self.all);test=lambda v:self.fam(v)
  else:
   z=getattr(self,kind);labels=sorted(set(z));test=lambda v:z==v
  held={};deleted={}
  for q in labels:
   m=test(q)
   held[str(q)]=self.metric(m)
   deleted[str(q)]=self.metric(~m)
  def vals(d,n,what):
   return [x['scores'][n][what]for x in d.values()if x and x['scores'][n][what]is not None]
  out={}
  for n in self.names:
   out[n]={}
   for nm,d in [('held',held),('deleted',deleted)]:
    for metric in ('skill','rank'):
     v=vals(d,n,metric)
     out[n][nm+metric.title()]=summary_values(v,metric=='skill')
  return out
 def cold(self,kind,objective='skill'):
  # The sole data-driven choice is the fixed candidate identity. The
  # score formulas and all their parameters remain frozen; no slopes fitted.
  z=getattr(self,kind);groups=sorted(set(z));folds=[];winners=C.Counter()
  for H in groups:
   held=z==H;structures=set(self.structure[held])
   trainbase=(~held)&~np.isin(self.structure,list(structures))
   for f in self.families(held):
    test=held&self.fam(f);train=trainbase&~self.fam(f)
    LT=self.logs(train);LE=self.logs(test)
    if LT is None or LE is None:continue
    if objective=='skill':j=int(np.argmin(LT[1]))
    else:
     rk=self.ranks(train)
     if rk is None:continue
     j=int(np.argmax(rk))
    winners[self.names[j]]+=1
    rank=self.ranks(test)
    folds.append((H,f,LE[0],LE[1],rank,j))
  if not folds:return None
  # Equal held domains/sources, then equal held families within each.
  # Each unordered pair appears in its two legitimate cold-start directions.
  by=C.defaultdict(list)
  for z in folds:by[z[0]].append(z)
  den=float(np.mean([np.mean([z[2]for z in v])for v in by.values()]))
  err=np.mean([np.mean([z[3]for z in v],axis=0)for v in by.values()],axis=0)
  chosen=float(np.mean([np.mean([z[3][z[5]]for z in v])for v in by.values()]))
  rank=np.mean([np.mean([z[4]for z in v if z[4]is not None],axis=0)for v in by.values()if any(z[4]is not None for z in v)],axis=0)
  cr=float(np.mean([np.mean([z[4][z[5]]for z in v if z[4]is not None])for v in by.values()if any(z[4]is not None for z in v)]))
  return {'folds':len(folds),'groups':len(by),'winnerCounts':dict(winners),'selectedSkill':1-chosen/den,
          'selectedRank':cr,'fixedSkill':{n:float(1-err[j]/den)for j,n in enumerate(self.names)},
          'fixedRank':{n:float(rank[j])for j,n in enumerate(self.names)},
          'foldSelectedSkill':summary_values([1-z[3][z[5]]/z[2]for z in folds],True)}

def summary_values(v,positive=False):
 if not v:return None
 return {'n':len(v),'min':float(min(v)),'median':float(np.median(v)),'max':float(max(v)),
         **({'positiveFraction':sum(z>0 for z in v)/len(v)}if positive else {})}
def report(B,ch,full=True):
 if not B:return None
 t=Table(B,CHANNELS[ch]);out={'all':t.metric(t.all),'byOrder':{str(p):t.metric(t.order==p)for p in sorted(set(t.order))},
   'bySource':{str(s):t.metric(t.source==s)for s in sorted(set(t.source))}}
 if full:
  out.update(domain=t.summarize_groups('domain'),family=t.summarize_groups('family'),
     coldDomainFamily=t.cold('domain'),coldSourceFamily=t.cold('source'))
 return out

def cross_report(B):
 if not B:return None
 keys=sorted(k for k,v in B.items()if v.n)
 if not keys:return None
 T=Index(keys);idx,w=T.weights(T.all);m=np.array([B[k].A/B[k].n for k in keys]);A=np.einsum('i,ijk->jk',w,m)
 d=np.sqrt(np.diag(A));cor=A/(d[:,None]*d[None,:])
 # Pair-orientation symmetry gives mean zero. These are three observed
 # channels, not explained variance of any proposed score.
 rank=np.empty((3,3))
 for j in range(3):
  v=np.array([B[k].rankN[j]for k in keys]);idx,u=T.weights(v>0)
  X=np.array([B[keys[i]].R[:,j]/v[i]for i in idx]);rank[:,j]=u@X
 nn=np.array([B[k].logn for k in keys]);i,u=T.weights(nn>0)
 p0=np.array([B[k].n for k in keys]);i0,wu=T.weights(T.all)
 coverage=float(wu@(nn/p0))
 M=np.einsum('i,ijk->jk',u,np.array([B[keys[j]].LogA/nn[j]for j in i]))
 E=np.einsum('i,ijk->jk',u,np.array([B[keys[j]].SSE/nn[j]for j in i]))
 Z=np.einsum('i,ijk->jk',u,np.array([B[keys[j]].Res/nn[j]for j in i]))
 dd=np.sqrt(np.diag(Z));res=Z/(dd[:,None]*dd[None,:])
 return {'groups':len(keys),'positiveTriples':sum(B[k].n for k in keys),
   'sameLeakageGradePositiveTriples':int(nn.sum()),'sameGradeWeightedCoverage':coverage,
   'sameGradeScoreLogRatioSkill':(1-E/np.diag(M)[None,:]).tolist(),
   'sameGradeResidualCorrelation':res.tolist(),
   'targetChannels':['trunc','coefficient','arithmetic'],'scoreRows':['relativeLinf','DqGradeThenMagnitude','K0'],
   'symmetricLogRatioCorrelation':cor.tolist(),'channelEigenvalues':np.linalg.eigvalsh(cor)[::-1].tolist(),
   'scoreRankConcordance':rank.tolist()}

def dataset(fn,name):
 meta,cases,counts=fn()
 seen={k for v in cases.values()for k in v};byOrder={}
 for p in sorted({MS[k]['order']for k in seen}):
  z=[k for k in seen if MS[k]['order']==p];byOrder[str(p)]={'methods':len(z),'families':len({MS[k]['family']for k in z})}
 result={'formulations':len(meta),'declaredStructureGroups':len({z['structure']for z in meta.values()}),
  'sourceCounts':dict(C.Counter(z['source']for z in meta.values())),'domains':len({z['domain']for z in meta.values()}),
  'scoreMetadata':{'methods':len(seen),'families':len({MS[k]['family']for k in seen}),'orders':byOrder},
  'sourceRowCounts':dict(counts),'contexts':len(cases),'analysis':{}}
 B,X=make_pairs(meta,cases,name)
 for ch,b in B.items():
  if b:
   result['analysis'][ch]=report(b,ch)
   v=result['analysis'][ch]['all'];print(name,ch,'rows',v['rows'],'groups',v['groups'],'scores',json.dumps(v['scores'],sort_keys=True),flush=True)
 result['crossChannel']=cross_report(X)
 # These are sensitivity analyses on the same observations, not new
 # independent validations. All original eligible scores remain frozen.
 result['sensitivity']={}
 for filt in ('publishedOnly','positiveWeights'):
  if filt=='publishedOnly'and not any(MS[k]['group']=='exact-nearby'for k in seen):continue
  b,x=make_pairs(meta,cases,name,filt)
  result['sensitivity'][filt]={k:report(v,k,False)for k,v in b.items()if v}
 return result

def latest_summaries():
 out={}
 for label,d,f in [
  ('analytic','erk-accuracy-analytic-nonpolynomial-holdout','expected-summary.json'),
  ('transport','erk-accuracy-transport-chart-holdout','expected-primary.json'),
  ('stiff','erk-accuracy-stiff-similarity-curvature-holdout','expected-primary.json'),
  ('removable','erk-accuracy-removable-analytic-rhs','expected-primary.json')]:
  x=read(d+'/'+f);z={}
  for ch in ('local-truncation','coefficient','arithmetic','oracleArithmetic','storedArithmetic','global-truncation','global-arithmetic'):
   z[ch]={str(p):{'pairs':n,'scores':{k:v for k,v in s.items()if k in ('conventionalL2','relativeL2','relativeMax','chainMagnitude','principal','twoGrade','leadingGradeMagnitude','signedLeak3','K0','Kcontext','sumAbsB')}}for p,n,s in x[ch]}
  out[label]=z
 return out

def main():
 P=argparse.ArgumentParser();P.add_argument('--repo',required=True,type=Path);P.add_argument('--out',type=Path);P.add_argument('--expected',type=Path);P.add_argument('--verbose',action='store_true')
 a=P.parse_args();configure(a.repo)
 START=time.monotonic();OUT={}
 for name,fn in [('broadMedian',broad),('laterMatched',detailed),('stateEnsembleRMS',ensemble)]:
  OUT[name]=dataset(fn,name)
  print('finished',name,'seconds',round(time.monotonic()-START,2),flush=True)
 LATEST=latest_summaries()
 X={'inputSHA256':PIN,'protocols':OUT,'methodCatalog':MS,'latestPublishedSummaries':LATEST,
    'scope':'No new solves; independent comparison protocols, not pooled population variance. Same-order pairs and conservative broad family labels. Nested domain/subtype/declared-structure/model/order/family-pair weights; actual RNE versus state RMS separate.'}
 # Provide a compact human-readable console summary in addition to the
 # deterministic complete artifact.
 Y={}
 for name,z in OUT.items():
  Y[name]={'counts':{k:z[k]for k in ('formulations','declaredStructureGroups','sourceCounts','domains','scoreMetadata','sourceRowCounts','contexts')},
   'channels':{ch:{'all':v['all'],'orders':{p:x['scores']for p,x in v['byOrder'].items()},
        'coldDomainFamily':v.get('coldDomainFamily'),'coldSourceFamily':v.get('coldSourceFamily'),
        'domain':v.get('domain'),'family':v.get('family')}for ch,v in z['analysis'].items()},
   'crossChannel':z['crossChannel'],
   'sensitivity':{f:{ch:v['all']for ch,v in x.items()}for f,x in z['sensitivity'].items()}}
 raw=canon(X);small=canon(Y)
 if a.verbose:
  print('PINS',json.dumps(PIN,sort_keys=True,separators=(',',':')),flush=True)
  print('LATEST',json.dumps(LATEST,sort_keys=True,separators=(',',':')),flush=True)
  print('SUMMARY',small.decode().strip(),flush=True)
 print('raw SHA256',hashlib.sha256(raw).hexdigest(),'bytes',len(raw),'compressed',len(gzip.compress(raw,mtime=0)),flush=True)
 if a.expected:
  e=json.loads(a.expected.read_text());assert e['rawSHA256']==hashlib.sha256(raw).hexdigest() and e['inputSHA256']==PIN
 if a.out:
  with gzip.GzipFile(filename=str(a.out),mode='wb',mtime=0)as f:f.write(raw)

if __name__=='__main__':main()
