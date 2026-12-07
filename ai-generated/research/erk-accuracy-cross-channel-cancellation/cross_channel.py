#!/usr/bin/env python3
"""Oracle aggregation of matched signed-error channel magnitudes; no solves."""
from pathlib import Path
import argparse,collections as C,gzip,hashlib,itertools,json,math,sys
import numpy as np
R=None;S=None
def configure(repo):
 global R,S
 R=Path(repo).resolve();sys.path.insert(0,str(R/'erk-accuracy-scorecard-revalidation'));import revalidate
 S=revalidate
 assert Path(S.__file__).resolve()==R/'erk-accuracy-scorecard-revalidation/revalidate.py'
 S.configure(R);S.source('erk-accuracy-scorecard-revalidation/revalidate.py');S.source('erk-accuracy-scorecard-revalidation/expected.json')
D='erk-accuracy-memory-electrodiffusion-holdout/';G='erk-accuracy-geometric-continuum-holdout/';E='erk-accuracy-external-exact-high-orders/';H='erk-accuracy-high-dimensional-holdout/'
CH=('truncation','coefficient','input','arithmetic');AG=('max','rss','sum')
def load():
 meta={};co=C.Counter();panels={'nativeCommon':{},'native113Memory':{},'oracleCommonGeometric':{}}
 S.add_meta(meta,S.read(G+'models.json'),'geometric+external')
 S.add_meta(meta,S.read(H+'catalog.json'),'high-dimensional')
 S.add_meta(meta,S.read(D+'catalog.json'),'memory-electrodiffusion')
 assert len(meta)==15
 ex=S.read(E+'design.json')
 for k in ('models.json','references.json.gz','observations.json.gz'):
  assert hashlib.sha256(S.source(G+k).read_bytes()).hexdigest()==ex['priorHashes'][k]
 def add(panel,key,k,v):
  k=S.normalize_name(k)
  if k in S.EXACT_ALIAS:co['exactAliasRowsExcluded']+=1;return
  if k not in S.MS:co['outOfCatalogRowsExcluded']+=1;return
  if not all(S.good(x)for x in v):co['missingOrNonfiniteRowsExcluded']+=1;return
  z=panels[panel].setdefault(key,{})
  assert k not in z,(panel,key,k)
  z[k]=tuple(v);co[panel+'Cells']+=1
 for root,tag in [(G,'format'),(E,'format'),(D,'formats')]:
  obs=S.read(root+('local-observations.json.gz'if root==D else 'observations.json.gz'))
  for block in obs:
   for r in block['observations']:
    if r.get('intendedInvalidStages',0):co['invalidIntendedRows']+=1;continue
    for q,w in r[tag].items():
     q=int(q)
     if q not in (11,24,53,113):continue
     if any(w.get('bad',[])):co['invalidFormatRows']+=1;continue
     key=(block['id'],r['state'],r['div']if root==D else r['step'],q)
     v=[r['truncation'],w['coefficient'],w['input'],w['arithmetic'],w['totalIncrement']]
     add('native113Memory'if q==113 else 'nativeCommon',key,r['method'],v)
     if 'oracleTotalIncrement'in w and 'oracleArithmetic'in w:
      add('oracleCommonGeometric',key,r['method'],v[:3]+[w['oracleArithmetic'],w['oracleTotalIncrement']])
 raw=S.read(H+'local-observations.json.gz')
 assert raw['columns']==['case','method','regime','divisor','bits','trunc','coeff','initial','arith','total','floor']
 for mid,k,i,d,q,t,c,n,r,v,floor in raw['rows']:
  if q not in (11,24,53):continue
  if floor:co['unresolvedReferenceRows']+=1;continue
  add('nativeCommon',(mid,i,d,q),k,[t,c,n,r,v])
 return meta,panels,dict(co)

def aggregate(v):
 x=v[:4];t=v[4];tot=sum(x);m=max(x);r=math.hypot(*x)
 assert r>0 and t>=0
 lower=max(0.,2*m-tot);viol=max(0.,lower-t,t-tot)/max(tot,t)
 assert viol<=5e-12,(v,viol)
 top=sorted(range(4),key=lambda j:(-x[j],j));bal=x[top[1]]>0 and x[top[0]]<=2*x[top[1]]
 return (m,r,tot),bal,'+'.join(sorted(CH[j]for j in top[:2])),(t/r)**2-1,viol
def weights(keys,mask):
 i=np.flatnonzero(mask)
 if not len(i):return i,None
 d={};q=np.array([d.setdefault(keys[j],len(d))for j in i],dtype=int);T=S.Index(list(d));ii,w=T.weights(T.all);assert len(ii)==len(d)
 n=np.bincount(q,minlength=len(d));v=w[q]/n[q];assert abs(v.sum()-1)<1e-10
 return i,v
def qtile(x,w,p):
 i=np.argsort(x,kind='stable');q=np.cumsum(w[i]);return float(x[i[min(len(i)-1,np.searchsorted(q,p,side='left'))]])
def qvec(x,w):return [qtile(x,w,p)for p in (.1,.5,.9)]
def simpl(x):return None if x is None else {k:x[k]for k in ('groups','domains','models','families','rows','logPairs','scores')}
class Cells:
 def __init__(self,meta,panels):
  ks=[];values=[];pred=[];bal=[];top=[];cross=[];fmt=[];viol=[];names=[]
  for (mid,i,h,q),v in sorted(panels.items()):
   for k,z in sorted(v.items()):
    m=S.MS[k];p=m['order'];f=m['family'];key=S.weight_keys(meta[mid],m,m,p)+(k,)
    v0,b,t,c,eps=aggregate(z);ks.append(key);values.append(z);pred.append(v0);bal.append(b);top.append(t);cross.append(c);fmt.append(q);viol.append(eps);names.append(k)
  self.keys=ks;self.x=np.asarray(values);self.pred=np.asarray(pred);self.bal=np.asarray(bal,dtype=bool);self.top=np.asarray(top);self.cross=np.asarray(cross);self.fmt=np.asarray(fmt);self.viol=np.asarray(viol);self.names=np.asarray(names)
  self.all=np.ones(len(ks),bool);self.domain=np.asarray([k[0]for k in ks],dtype=object);self.order=np.asarray([k[4]for k in ks]);self.family=np.asarray([k[5][0]for k in ks],dtype=object);self.source=np.asarray([k[6]for k in ks],dtype=object)
 def report(self,mask):
  i,w=weights(self.keys,mask)
  if not len(i):return None
  t=self.x[i,4];r=t/self.pred[i,1];s=t/self.pred[i,2]
  pred={}
  for j,n in enumerate(AG):
   v=t/self.pred[i,j];m=v>0
   pred[n]={'factorTwoFraction':float(w@((v>=.5)&(v<=2))),
      'logRatioQuantiles':qvec(np.log2(v[m]),w[m]/w[m].sum())if np.any(m)else None}
  return {'cells':len(i),'models':len(set(self.keys[j][3]for j in i)),'families':len(set(self.family[i])),
    'domains':len(set(self.domain[i])),'orderCount':len(set(self.order[i])),
    'balancedFraction':float(w@self.bal[i]),'positiveTotalFraction':float(w@(t>0)),
    'totalOverRSSQuantiles':qvec(r,w),'totalOverSumQuantiles':qvec(s,w),'normalizedCrossQuantiles':qvec(self.cross[i],w),
    'negativeCrossFraction':float(w@(self.cross[i]<0)),'weightedMeanNormalizedCross':float(w@self.cross[i]),
    'oracleAggregates':pred,'maxTriangleViolationRelative':float(self.viol[i].max())}
 def slices(self):
  out={'all':self.report(self.all),'balanced':self.report(self.bal)}
  for k,x in [('format',self.fmt),('order',self.order),('domain',self.domain),('source',self.source),('family',self.family),('dominantPair',self.top)]:
   out[k]={str(v):{'all':self.report(x==v),'balanced':self.report((x==v)&self.bal)}for v in sorted(set(x))}
  out['deletionSensitivity']={}
  for k,x in [('domain',self.domain),('family',self.family),('source',self.source)]:
   o={}
   for subset,b in [('all',self.all),('balanced',self.bal)]:
    z=[self.report(b&(x!=v))for v in sorted(set(x))];z=[r for r in z if r]
    o[subset]={'n':len(z),'medianTotalOverRSSRange':[min(v['totalOverRSSQuantiles'][1]for v in z),max(v['totalOverRSSQuantiles'][1]for v in z)]if z else None,
      'negativeCrossFractionRange':[min(v['negativeCrossFraction']for v in z),max(v['negativeCrossFraction']for v in z)]if z else None}
   out['deletionSensitivity'][k]=o
  return out

def pairs(meta,panel):
 B={};witness=None
 for (mid,i,h,q),v in sorted(panel.items()):
  order=C.defaultdict(list)
  for k in v:order[S.MS[k]['order']].append(k)
  m0={k:aggregate(z)for k,z in v.items()}
  for p,ks in order.items():
   for n,m in itertools.combinations(sorted(ks),2):
    x,y=S.MS[n],S.MS[m]
    if x['family']==y['family']:continue
    key=S.weight_keys(meta[mid],x,y,p);a,b=m0[n],m0[m]
    pred=[(S.sign(x-y),math.log2(x)-math.log2(y))for x,y in zip(a[0],b[0])]
    tags=['all','format'+str(q)]
    bal=a[1]and b[1]
    if bal:tags+=['bothBalanced','balancedFormat'+str(q)]
    t,u=v[n][4],v[m][4]
    if min(t,u)>0:
     rat=max(t/u,u/t)
     if rat>=2:
      tags+=['materialFactorTwo']
      if bal:tags+=['bothBalancedMaterialFactorTwo']
     if S.sign(t-u)*pred[1][0]<0 and (witness is None or rat>witness['actualRatio']):
      witness={'context':[mid,i,h,q],'methods':[n,m],'channels':[list(v[n]),list(v[m])],
       'oracleAggregates':[list(a[0]),list(b[0])],'actualRatio':rat,'bothBalanced':bool(bal)}
    for k in tags:
     z=B.setdefault(k,{})
     if key not in z:z[key]=S.Bucket(len(AG))
     z[key].add((v[n][4],v[m][4]),pred)
 out={}
 for name,A0 in B.items():
  T=S.Table(A0,AG)
  out[name]={'all':simpl(T.metric(T.all)),'order':{str(p):simpl(T.metric(T.order==p))for p in sorted(set(T.order))},
   'heldDomain':T.summarize_groups('domain'),'heldFamily':T.summarize_groups('family'),'heldSource':T.summarize_groups('source')}
 return out,witness

def cell_witness(rows):
 z=None
 for key,v in rows.items():
  for k,a in v.items():
   b,balanced,ch,cross,violation=aggregate(a);t=a[4]
   if t>0 and (z is None or t/b[1]<z['totalOverRSS']):z={'context':list(key),'method':k,'channels':list(a),'oracleAggregates':list(b),'totalOverRSS':t/b[1],'balanced':bool(balanced),'dominantPair':ch}
 return z

def analyze(meta,panels,COVER,scope):
 out={}
 for label,rows in panels.items():
  c=Cells(meta,rows);r=c.slices();p,w=pairs(meta,rows)
  out[label]={'cells':r,'pairs':p,'largestRSSRankReversal':w,'smallestPositiveTotalOverRSS':cell_witness(rows)}
  print(label,'cells',r['all']['cells'],'balanced',r['balanced']['cells']if r['balanced']else 0,'pairLogSkill',json.dumps(p['all']['all']['scores'],sort_keys=True),'bothBalanced',json.dumps(p['bothBalanced']['all']['scores'],sort_keys=True)if 'bothBalanced'in p else None,flush=True)
 return {'inputSHA256':S.PIN,'coverage':COVER,'scope':scope,'protocols':out}
def emit(z,a):
 raw=S.canon(z);print('PINS',json.dumps(S.PIN,sort_keys=True,separators=(',',':')),flush=True);print('raw SHA256',hashlib.sha256(raw).hexdigest(),'bytes',len(raw),'gzip',len(gzip.compress(raw,mtime=0)),flush=True)
 if a.verbose:print('SUMMARY',raw.decode().strip(),flush=True)
 if a.expected:
  e=json.load(a.expected.open());assert e['rawSHA256']==hashlib.sha256(raw).hexdigest()and e['inputSHA256']==S.PIN
 if a.out:
  with gzip.GzipFile(filename=str(a.out),mode='wb',mtime=0)as f:f.write(raw)
 return raw
def main():
 P=argparse.ArgumentParser();P.add_argument('--repo',required=True,type=Path);P.add_argument('--out',type=Path);P.add_argument('--expected',type=Path);P.add_argument('--verbose',action='store_true')
 a=P.parse_args();configure(a.repo);meta,panels,COVER=load()
 z=analyze(meta,panels,COVER,'Matched local norm channels only; oracle magnitude aggregation, not intrinsic prediction or independent ODE sampling. No fitted scores.')
 emit(z,a)
if __name__=='__main__':main()
