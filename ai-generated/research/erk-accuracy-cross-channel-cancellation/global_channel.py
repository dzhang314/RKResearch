#!/usr/bin/env python3
"""Matched archived global stored-state error channels and local transfer."""
from pathlib import Path
import argparse,collections,itertools,json,math,sys
import numpy as np
LOCAL='erk-accuracy-cross-channel-cancellation/'
BASE_SHA='c0d73ec8637b1472614f6e916276a2224f6031f7b74c0cce6166c8527bc8534b'
def configure(repo):
 global R,C,S,D,H
 R=Path(repo).resolve();sys.path.insert(0,str(R/LOCAL));import cross_channel
 C=cross_channel;C.configure(R);S=C.S;D=C.D;H=C.H
 S.source(LOCAL+'cross_channel.py')
 assert S.read(LOCAL+'expected.json')['rawSHA256']==BASE_SHA
 for f in (D+'run.py',H+'study.py',H+'reference.py'):S.source(f)
def load():
 meta={};S.add_meta(meta,S.read(D+'catalog.json'),'memory-electrodiffusion');S.add_meta(meta,S.read(H+'catalog.json'),'high-dimensional')
 assert len(meta)==10
 panels={'globalH8Common':{},'globalH8Memory113':{},'globalH2Highdim':{}}
 loc={};co=collections.Counter()
 def add(target,key,k,v,tag):
  k=S.normalize_name(k)
  if k in S.EXACT_ALIAS:co[tag+'ExactAliasExcluded']+=1;return
  if k not in S.MS:co[tag+'OutOfCatalogExcluded']+=1;return
  if not all(S.good(x)for x in v):co[tag+'InvalidMagnitudes']+=1;return
  z=target.setdefault(key,{})
  assert k not in z,(tag,key,k);z[k]=tuple(v);co[tag+'Cells']+=1
 for b in S.read(D+'global-observations.json.gz'):
  co['memoryGlobalFailures']+=len(b['failures'])
  for r in b['observations']:
   div=r['div'];assert div in (1,2)
   for q,w in r['formats'].items():
    q=int(q);assert q in (11,24,53,113)
    tag='globalH8Memory113'if q==113 else 'globalH8Common'
    add(panels[tag],(b['id'],8,div,q),r['method'],[r['truncation'],w['coefficient'],w['input'],w['arithmetic'],w['total']],tag)
 d=S.read(H+'global-observations.json.gz')
 assert d['columns']==['case','method','divisor','bits','horizon','steps','trunc','coeff','initial','arith','total','floor']
 for mid,k,div,q,h,n,t,c,i,r,v,floor in d['rows']:
  assert h in (2,8)and div in (1,2)and n==h*div and q in (11,24,53)
  if floor:co['highdimGlobalFloorExcluded']+=1;continue
  tag='globalH8Common'if h==8 else 'globalH2Highdim'
  add(panels[tag],(mid,h,div,q),k,[t,c,i,r,v],tag)
 # Exactly the initial local state and same step. Other archived local
 # flow states and finer meshes are not used for this paired comparison.
 for b in S.read(D+'local-observations.json.gz'):
  for r in b['observations']:
   if r['state']!=0 or r['div']not in (1,2):continue
   for q,w in r['formats'].items():
    q=int(q)
    if q not in (11,24,53,113):continue
    add(loc,(b['id'],8,r['div'],q),r['method'],[r['truncation'],w['coefficient'],w['input'],w['arithmetic'],w['totalIncrement']],'localInitial')
 d=S.read(H+'local-observations.json.gz')
 assert d['columns']==['case','method','regime','divisor','bits','trunc','coeff','initial','arith','total','floor']
 for mid,k,state,div,q,t,c,i,r,v,floor in d['rows']:
  if state!=0 or div not in (1,2)or q not in (11,24,53):continue
  if floor:co['localHighdimFloorExcluded']+=1;continue
  add(loc,(mid,8,div,q),k,[t,c,i,r,v],'localInitial')
 def match(target,source):
  x={}
  for key,v in target.items():
   for k in v:
    if key not in source or k not in source[key]:
     co['missingMatchedSource']+=1;continue
    x.setdefault(key,{})[k]=source[key][k]
  assert sum(map(len,x.values()))==sum(map(len,target.values()))
  return x
 panels['localMatchedH8Common']=match(panels['globalH8Common'],loc)
 panels['localMatchedH8Memory113']=match(panels['globalH8Memory113'],loc)
 early={(k[0],8,k[2],k[3]):v for k,v in panels['globalH2Highdim'].items()}
 later={k:v for k,v in panels['globalH8Common'].items()if meta[k[0]]['source']=='high-dimensional'}
 assert set(early)==set(later)
 early=match(later,early)
 assert co['memoryGlobalFailures']==0 and co['missingMatchedSource']==0
 return meta,panels,early,later,dict(co)
def common_rows(meta,P,T):
 keys=[];arr=[];fmt=[];src=[];order=[]
 assert set(P)==set(T)
 for key,x in sorted(T.items()):
  z=P[key];assert set(z)==set(x)
  mid,h,div,q=key
  for k in sorted(x):
   m=S.MS[k];v,w=z[k],x[k]
   a,b=C.aggregate(v),C.aggregate(w)
   t,u=v[4],w[4];assert t>0 and u>0
   r,s=t/a[0][1],u/b[0][1]
   d0=int(np.argmax(v[:4]));d1=int(np.argmax(w[:4]))
   keys.append(S.weight_keys(meta[mid],m,m,m['order'])+(k,))
   arr.append([int(a[1]),int(b[1]),d0,d1,r,s,math.log2(s)-math.log2(r),a[3],b[3],b[3]-a[3]])
   fmt.append(q);src.append(meta[mid]['source']);order.append(m['order'])
 return keys,np.asarray(arr),np.asarray(fmt),np.asarray(src),np.asarray(order)
def transitions(meta,P,T):
 keys,A,q,source,order=common_rows(meta,P,T)
 def report(mask):
  i,w=C.weights(keys,mask)
  if not len(i):return None
  V=A[i];l,g=V[:,0],V[:,1];a,b=V[:,2],V[:,3]
  B=[[float(w@((l==j)&(g==k)))for k in range(2)]for j in range(2)]
  M=[[float(w@((a==j)&(b==k)))for k in range(4)]for j in range(4)]
  return {'cells':len(i),'balanceJointFraction':B,'largestChannelJointFraction':M,
    'sourceBalancedFraction':float(w@l),'targetBalancedFraction':float(w@g),
    'sameLargestChannelFraction':float(w@(a==b)),
    'sourceTotalOverRSSQuantiles':C.qvec(V[:,4],w),'targetTotalOverRSSQuantiles':C.qvec(V[:,5],w),
    'deltaLog2RatioQuantiles':C.qvec(V[:,6],w),'deltaNormalizedCrossQuantiles':C.qvec(V[:,9],w),
    'sourceLargest':[float(w@(a==j))for j in range(4)],'targetLargest':[float(w@(b==j))for j in range(4)]}
 ret={'all':report(np.ones(len(A),bool)),'labels':list(C.CH)}
 for k,x in [('format',q),('source',source),('order',order)]:
  ret[k]={str(v):report(x==v)for v in sorted(set(x))}
 return ret
TRANSFER=('sourceMax','sourceRSS','sourceSum','sourceActual','targetRSS')
def transfer(meta,P,T):
 B={}
 for (mid,i,h,q),v in sorted(T.items()):
  z=P[mid,i,h,q];assert set(v)==set(z)
  order=collections.defaultdict(list)
  for k in v:order[S.MS[k]['order']].append(k)
  A={k:C.aggregate(x)for k,x in z.items()};G={k:C.aggregate(x)for k,x in v.items()}
  for p,ks in order.items():
   for n,m in itertools.combinations(sorted(ks),2):
    x,y=S.MS[n],S.MS[m]
    if x['family']==y['family']:continue
    key=S.weight_keys(meta[mid],x,y,p)
    a,b=(*A[n][0],z[n][4],G[n][0][1]),(*A[m][0],z[m][4],G[m][0][1])
    pred=[(S.sign(x-y),math.log2(x)-math.log2(y)if min(x,y)>0 else None)for x,y in zip(a,b)]
    gt,gu=v[n][4],v[m][4]
    bal=G[n][1]and G[m][1]
    tags=['all','format'+str(q)]
    if bal:tags.append('targetBothBalanced')
    if A[n][1]and A[m][1]:tags.append('sourceBothBalanced')
    if min(gt,gu)>0 and max(gt/gu,gu/gt)>=2:
     tags.append('targetMaterialFactorTwo')
     if bal:tags.append('targetBalancedMaterialFactorTwo')
    for k in tags:
     b0=B.setdefault(k,{})
     if key not in b0:b0[key]=S.Bucket(len(TRANSFER))
     b0[key].add((gt,gu),pred)
 out={}
 for k,b in B.items():
  t=S.Table(b,TRANSFER)
  out[k]={'all':C.simpl(t.metric(t.all)),'order':{str(p):C.simpl(t.metric(t.order==p))for p in sorted(set(t.order))},
    'heldDomain':t.summarize_groups('domain'),'heldFamily':t.summarize_groups('family'),'heldSource':t.summarize_groups('source')}
 return out
def main():
 P=argparse.ArgumentParser();P.add_argument('--repo',required=True,type=Path);P.add_argument('--out',type=Path);P.add_argument('--expected',type=Path);P.add_argument('--verbose',action='store_true')
 a=P.parse_args();configure(a.repo)
 meta,panels,early,later,co=load()
 z=C.analyze(meta,panels,co,'Archived global stored-state channels and exactly matched initial local increment counterparts, never pooled; no oracle RHS global total in these inputs, no simulations or new ODE count.')
 T={}
 for label,P,Q in [('localToGlobalCommon',panels['localMatchedH8Common'],panels['globalH8Common']),('localToGlobal113',panels['localMatchedH8Memory113'],panels['globalH8Memory113']),('globalH2ToH8Highdim',early,later)]:
  t=transitions(meta,P,Q);u=transfer(meta,P,Q);T[label]={'transitions':t,'transfer':u}
  print(label,'balancedFraction',t['all']['sourceBalancedFraction'],t['all']['targetBalancedFraction'],'sourceToTarget',json.dumps(u['all']['all']['scores'],sort_keys=True),flush=True)
 z['comparisons']=T;z['priorLocalRawSHA256']=BASE_SHA
 C.emit(z,a)
 return z
if __name__=='__main__':main()
