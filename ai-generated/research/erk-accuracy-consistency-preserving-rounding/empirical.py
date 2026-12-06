"""Reapply exact rounded output weights at the previous frozen benign states.

No new flow reference or application structure. The old and new weight
vectors use identical stage computations, including direct arithmetic order.
"""
import argparse,json,gzip,hashlib,sys,time,math,os
from collections import defaultdict
from pathlib import Path
P=argparse.ArgumentParser();P.add_argument('--repo',type=Path,required=True);P.add_argument('--cache',type=Path,default=Path('empirical-cache'));P.add_argument('--only',nargs='*')
a=P.parse_args();R=a.repo;W=R/'erk-accuracy-canonical-conditioning-empirical';GEO=R/'erk-accuracy-geometric-continuum-holdout';EXT=R/'erk-accuracy-external-exact-high-orders'
for p in (W,EXT,GEO,R/'erk-accuracy-scalar-minimax-profile'):sys.path.insert(0,str(p))
from catalog import catalog,load_file
from conditioning import Domain
from scalar_profile import Q,cv
import gmpy2 as g
from flint import arb,ctx
from models import Program
from sample import rep,run,valid,rmserr
from balanced import rn
T,H=catalog(R);B=load_file('balanced-weights.json.gz')
I={};OLD={}
def read(d,f):
 p=R/d/f;I[d+'/'+f]=hashlib.sha256(p.read_bytes()).hexdigest();return load_file(p)
for d,f in [
 ('erk-accuracy-geometric-continuum-holdout','observations.json.gz'),
 ('erk-accuracy-external-exact-high-orders','observations.json.gz'),
 ('erk-accuracy-he-huang-qd-exact-reconstruction','qd-observations.json.gz'),
 ('erk-accuracy-feagin-exact-reconstruction','observations.json.gz'),
 ('erk-accuracy-hairer-ono-curtis-exact-reconstruction','observations.json.gz'),
 ('erk-accuracy-baker-exact-reconstruction','observations.json.gz'),
 ('erk11-min17-accuracy-stability','observations.json.gz'),
 ('erk12-current-upper20-accuracy-stability','observations.json.gz')]:
 for z in read(d,f):
  m=z['id']
  for v in z['observations']:
   k={'classical':'RK4','three-eighths':'3/8','HeHuangQD4':'RK4'}.get(v['method'],v['method'])
   if k not in B:continue
   key=m,k,v['state'],v['step']
   if key in OLD:
    t=OLD[key];assert v['intendedInvalidStages']==t['intendedInvalidStages']
    for q,u in v['format'].items():
     w=t['format'][q]
     assert u['bad']==w['bad']and all(math.isclose(u[n],w[n],rel_tol=1e-12,abs_tol=1e-85)for n in ('coefficient','arithmetic','totalIncrement','storedTotal'))
   OLD[key]=v
MODELS=read(GEO.name,'models.json');REF={z['id']:{(v['state'],v['step']):v for v in z['references']}for z in read(GEO.name,'references.json.gz')}
for f in ('sample.py','models.py','jets.py','core.py'):I[GEO.name+'/'+f]=hashlib.sha256((GEO/f).read_bytes()).hexdigest()
I['erk11-min17-accuracy-stability/rounding-margin.json']=hashlib.sha256((R/'erk11-min17-accuracy-stability'/'rounding-margin.json').read_bytes()).hexdigest()
I['erk-accuracy-canonical-conditioning-empirical/catalog.py']=hashlib.sha256((W/'catalog.py').read_bytes()).hexdigest()
# Freeze all qualifying method/format variants, no result-based selection.
USE={}
for k,z in B.items():
 if z.get('literalAliasOf')or(a.only and k not in a.only)or not any(x[1]==k for x in OLD):continue
 s=[q for q in (11,24,53)if Q(z['formats'][str(q)]['nearestConsistencyResidual'])and z['formats'][str(q)]['extended']['feasible']]
 if s:USE[k]=s
def rounded(D,T,q):
 A,b=T;U={}
 if D.kind=='rational':
  return (tuple(tuple(rn(x,q)for x in row)for row in A),tuple(rn(v,q)for v in b)),U
 if D.kind=='algebra':
  return (tuple(tuple(D.ring.dyadic_round(x,q)for x in row)for row in A),tuple(D.ring.dyadic_round(x,q)for x in b)),U
 def rr(x,i,j):
  l,h=(rn(v,q)for v in x)
  if l==h:return l
  assert l<=0<=h and max(abs(l),abs(h))<Q(1,10**190)and (i,j)==(11,10)
  U[i,j]=(l,h);return Q(0)
 return (tuple(tuple(rr(v,i,j)for j,v in enumerate(row))for i,row in enumerate(A)),tuple(rr(v,len(b),j)for j,v in enumerate(b))),U
def pairs(m,P,A,b,c,y,h,bits):
 # Same direct separate-operation stage and output summation order as sample.run.
 X,B0=rep((A,b),bits);Y,C0=rep((A,c),bits);assert X==Y
 d=len(y)
 with g.context(precision=bits):
  F=g.mpfr;zero=F(0);x=tuple(F(v)for v in y);h=F(h);f=P.evaluator(F);K=[];bad=0
  def cmb(row):
   z=[zero]*d
   for j,a in row:
    for i,w in enumerate(K[j]):z[i]=z[i]+a*w
   return tuple(h*v for v in z)
  for row in X:
   v=x if not row else tuple(a+b for a,b in zip(x,cmb(row)))
   bad+=not bool(valid(m,v));K.append(f(v))
   if not all(g.is_finite(v)for v in K[-1]):raise ArithmeticError('nonfinite slope')
  a,b=cmb(B0),cmb(C0);u=tuple(v+w for v,w in zip(x,a));v=tuple(v+w for v,w in zip(x,b))
  assert all(g.is_finite(t)for t in (*a,*b,*u,*v))
 return (a,b),(u,v),bad
def exact_interval_step(P,A,b,unknown,y,h):
 # Only needed for the previously certified tiny unresolved min17 tap.
 ctx.prec=448;d=len(y);f=P.evaluator(cv);x=tuple(map(cv,y));h=cv(h);K=[]
 def coeff(v,i,j):
  if (i,j)in unknown:return cv(unknown[i,j][0]).union(cv(unknown[i,j][1]))
  return cv(v)
 def cmb(row,i):
  z=[arb(0)for _ in y]
  for j,v in enumerate(row):
   c=coeff(v,i,j)
   if c.is_zero():continue
   z=[x+c*w for x,w in zip(z,K[j])]
  return tuple(h*v for v in z)
 last=1+max(i for i,v in enumerate(b)if v)
 for i,row in enumerate(A[:last]):K.append(f(tuple(a+b for a,b in zip(x,cmb(row,i)))))
 return cmb(b[:last],len(b))
def near(a,b):return math.isclose(a,b,rel_tol=5e-11,abs_tol=1e-78)
def gzipwrite(p,x):
 with gzip.GzipFile(p,'wb',mtime=0)as f:f.write(json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
TAB={}
ctx.prec=448
for k,qs in USE.items():
 D=Domain(T[k]);z=T[k]['table'];r320,_=rounded(D,z,320);r384,_=rounded(D,z,384)
 S={}
 for q in qs:
  old=T[k];f=B[k]['formats'][str(q)]
  (A,b),U=rounded(D,z,q);bn=tuple(map(Q,f['extended']['balanced']))
  assert list(map(str,b))==f['nearest']and sum(b)!=1 and sum(bn)==1
  assert [i for i,v in enumerate(b)if v]==[i for i,v in enumerate(bn)if v]
  S[q]=(A,b,bn,U)
 TAB[k]=(r320,r384,S);Domain.value.cache_clear()
print('frozen methods',len(TAB),'variants',sum(map(len,USE.values())),flush=True)
a.cache.mkdir(parents=True,exist_ok=True)
version=hashlib.sha256(Path(__file__).read_bytes()+Path('balanced-weights.json.gz').read_bytes()+json.dumps(I,sort_keys=True).encode()+json.dumps(USE,sort_keys=True).encode()).hexdigest()
OUT=[]
for m in MODELS:
 mid=m['id'];f=a.cache/(mid+'.json.gz');t0=time.monotonic()
 if f.exists():
  z=load_file(f)
  if z.get('version')==version:OUT.append(z['data']);print(mid,'resumed',flush=True);continue
 P0=Program(m);rows=[];checks=[];missing=[]
 for i,s in enumerate(m['states']):
  y=tuple(map(Q,s['y']));Yq={q:tuple(rn(v,q)for v in y)for q in (11,24,53)}
  for j,h in enumerate(map(Q,m['steps'])):
   ref=REF[mid][i,j];truth=tuple(Q(a)-b for a,b in zip(ref['endpoint'],y));endpoint=tuple(map(Q,ref['endpoint']))
   for k,(intended,intended384,S)in TAB.items():
    key=mid,k,i,j
    old=OLD.get(key)
    if old is None or old['intendedInvalidStages']:
     for q in S:missing.append((k,i,j,q,'missing/invalid intended'))
     continue
    delta,_,bad=run(m,intended,P0,y,h,320);assert not bad
    for q,(A,b,c,U)in S.items():
     r=old['format'].get(str(q));row={'method':k,'state':i,'step':j,'bits':q,'channels':{}}
     if r is None:missing.append((k,i,j,q,'missing format'));continue
     if not r['bad'][0]:
      x,_,bc=pairs(m,P0,A,b,c,y,h,320);assert not bc
      v=[rmserr(z,delta,m)for z in x];assert near(v[0],r['coefficient']),(key,q,'coefficient',v[0],r['coefficient'])
      row['channels']['coefficient']=v
      if i==0 and j in (0,2):
       z,_,b4=pairs(m,P0,A,b,c,y,h,384);assert not b4
       err=max(rmserr(u,v,m)for u,v in zip(x,z));assert err<1e-75*(1+rmserr(x[1],tuple(Q(0)for _ in y),m))
       checks.append({'method':k,'state':i,'step':j,'bits':q,'precisionReplayDifference':err})
      if U:
       z=exact_interval_step(P0,A,c,U,y,h);mx=max(float(abs(v-cv(Q(w))).upper())for v,w in zip(z,x[1]))
       assert mx<1e-75*(1+max(abs(float(v))for v in y)),(key,q,'min17 interval',mx)
       row['isolatedTapExactIncrementBound']=mx
     if not any(r['bad'][1:3]):
      yq=Yq[q];d,_,bd=pairs(m,P0,A,b,c,yq,h,320);v,u,br=pairs(m,P0,A,b,c,yq,h,q);assert not bd and not br
      try:h0,_,bh=run(m,intended,P0,yq,h,320)
      except (ArithmeticError,ZeroDivisionError,ValueError):h0=None;bh=True
      Aerr=[rmserr(x,y,m)for x,y in zip(v,d)];assert near(Aerr[0],r['arithmetic']),(key,q,'arithmetic',Aerr[0],r['arithmetic'])
      Terr=[rmserr(x,truth,m)for x in v];assert near(Terr[0],r['totalIncrement'])
      STe=[rmserr(x,endpoint,m)for x in u];assert near(STe[0],r['storedTotal'])
      row['channels'].update(arithmetic=Aerr,totalIncrement=Terr,storedTotal=STe)
      if not bh:row['channels']['combinedRoundingAtStoredInput']=[rmserr(x,h0,m)for x in v]
     rows.append(row)
  print(mid,i,'records',len(rows),'missing',len(missing),'seconds',round(time.monotonic()-t0,1),flush=True)
 z={'id':mid,'rows':rows,'checks':checks,'missing':missing};OUT.append(z)
 gzipwrite(f,{'version':version,'data':z})
gzipwrite('observations.json.gz',OUT)
Path('empirical-input-hashes.json').write_text(json.dumps(I,sort_keys=True,indent=1)+'\n')
Path('empirical-design.json').write_text(json.dumps({'methodFormats':USE,'models':[m['id']for m in MODELS],
 'states':6,'steps':3,'formats':[11,24,53],
 'scope':'Frozen all inconsistent-RNE methods with globally certified consistency repair and prior matched observation, no new flow reference or model count. Direct same stage/operation sequence, altered output weights only.'},sort_keys=True,indent=1)+'\n')
