"""Frozen paired output-only intervention; unchanged direct stage arithmetic."""
import argparse,json,gzip,hashlib,sys,time,math
from pathlib import Path
from collections import defaultdict
P=argparse.ArgumentParser()
P.add_argument('--repo',type=Path,required=True);P.add_argument('--balanced',type=Path)
P.add_argument('--cache',type=Path,default=Path('cache'));P.add_argument('--only',nargs='*')
a=P.parse_args();R=a.repo;W=R/'erk-accuracy-canonical-conditioning-empirical';GEO=R/'erk-accuracy-geometric-continuum-holdout';EXT=R/'erk-accuracy-external-exact-high-orders'
B0=a.balanced or R/'erk-accuracy-consistency-preserving-rounding'
for p in (W,EXT,GEO,R/'erk-accuracy-scalar-minimax-profile',B0):sys.path.insert(0,str(p))
from catalog import catalog,load_file
from conditioning import Domain
from scalar_profile import Q,cv
from balanced import relative_cost
from output import *
from flint import arb,ctx
from models import Program
from sample import rep,valid,rmserr

T,H=catalog(R);B=load_file(B0/'balanced-weights.json.gz')
I={};OLD={};BR={}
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
for f in ('balanced-weights.json.gz','observations.json.gz','balanced-grade-profiles.json.gz'):
 I['erk-accuracy-consistency-preserving-rounding/'+f]=hashlib.sha256((B0/f).read_bytes()).hexdigest()
for z in load_file(B0/'observations.json.gz'):
 for v in z['rows']:BR[z['id'],v['method'],v['state'],v['step'],v['bits']]=v['channels']
MODELS=read(GEO.name,'models.json');REF={z['id']:{(v['state'],v['step']):v for v in z['references']}for z in read(GEO.name,'references.json.gz')}
for f in ('sample.py','models.py','jets.py','core.py'):I[GEO.name+'/'+f]=hashlib.sha256((GEO/f).read_bytes()).hexdigest()
I['erk11-min17-accuracy-stability/rounding-margin.json']=hashlib.sha256((R/'erk11-min17-accuracy-stability'/'rounding-margin.json').read_bytes()).hexdigest()
for f in ('catalog.py','conditioning.py'):I[W.name+'/'+f]=hashlib.sha256((W/f).read_bytes()).hexdigest()
I.update(H)
# Freeze all 67 distinct literal tables and three formats, not just
# those with successful consistency-preserving stored-float repair.
USE=[k for k,z in B.items()if not z.get('literalAliasOf')and(not a.only or k in a.only)]
QS=(11,24,53)
def rounded(D,T,q):
 A,b=T;U={}
 if D.kind=='rational':
  return (tuple(tuple(rn(x,q)for x in row)for row in A),tuple(rn(v,q)for v in b)),U
 if D.kind=='algebra':
  return (tuple(tuple(D.ring.dyadic_round(x,q)for x in row)for row in A),tuple(D.ring.dyadic_round(x,q)for x in b)),U
 def rr(x,i,j):
  l,h=(rn(v,q)for v in x)
  if l==h:return l
  assert l<=0<=h and max(abs(l),abs(h))<Q(1,10**190)and(i,j)==(11,10)
  U[i,j]=(l,h);return Q(0)
 return (tuple(tuple(rr(v,i,j)for j,v in enumerate(row))for i,row in enumerate(A)),tuple(rr(v,len(b),j)for j,v in enumerate(b))),U

def stages(m,P,A,b,y,h,bits):
 X,B0=rep((A,b),bits);d=len(y)
 with g.context(precision=bits):
  F=g.mpfr;zero=F(0);x=tuple(F(v)for v in y);h=F(h);f=P.evaluator(F);K=[];bad=0
  for row in X:
   if row:
    z=[zero]*d
    for j,a in row:
     for i,w in enumerate(K[j]):z[i]=z[i]+a*w
    v=tuple(a+h*b for a,b in zip(x,z))
   else:v=x
   bad+=not bool(valid(m,v));K.append(f(v))
   if not all(g.is_finite(v)for v in K[-1]):raise ArithmeticError('nonfinite slope')
 return tuple(K),x,h,bad

def exact_interval_step(P,A,b,unknown,y,h):
 ctx.prec=448;d=len(y);f=P.evaluator(cv);x=tuple(map(cv,y));h=cv(h);K=[]
 def coeff(v,i,j):
  if(i,j)in unknown:return cv(unknown[i,j][0]).union(cv(unknown[i,j][1]))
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

def compare0(m,a,b):return rmserr(a,b,m)
def absnorm(m,x):return rmserr(x,(Q(0),)*len(x),m)
def norm0(m,a,b):return rmserr(tuple(map(Q,a)),tuple(map(Q,b)),m)
def near(a,b):return math.isclose(a,b,rel_tol=5e-11,abs_tol=1e-78)
def gzipwrite(p,x):
 with gzip.GzipFile(p,'wb',mtime=0)as f:f.write(json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
def safe_stages(m,P,A,b,y,h,bits):
 try:return stages(m,P,A,b,y,h,bits)
 except (ArithmeticError,ZeroDivisionError,ValueError):return None
def high_out(S,weights,q):
 K,x,h,bad=S
 return {v:direct(K,b,h,q)for v,b in weights.items()}
def interval_max(P,A,b,U,y,h,z):
 v=exact_interval_step(P,A,b,U,y,h)
 return max(float(abs(a-cv(Q(w))).upper())for a,w in zip(v,z))
def bounds0(lo,hi):
 return [str(lo),str(hi)]

TAB={};ALG={};ctx.prec=448
for k in USE:
 D=Domain(T[k]);z=T[k]['table'];r320,_=rounded(D,z,320);r384,_=rounded(D,z,384);S={};C={}
 for q in QS:
  f=B[k]['formats'][str(q)];(A,b),U=rounded(D,z,q);be=effective(b);bb=None
  assert list(map(str,b))==f['nearest'] and sum(be)==1
  assert be[1:]==b[1:] and be[0]-b[0]==1-sum(b)
  assert rn(be[0],320)==be[0] # exact representation at high replay precision
  if f['extended']['feasible']:
   bb=tuple(map(Q,f['extended']['balanced']));assert sum(bb)==1
  # Stage 1 has zero abscissa. The degree-two elementary weight, and
  # every higher tree weight, therefore agrees exactly for b and be.
  c=[sum(row)for row in A];assert c[0]==0
  w=sum(v*x for v,x in zip(b,c));assert w==sum(v*x for v,x in zip(be,c))
  l=h=w
  for(i,j),(lo,hi)in U.items():
   x,y=b[i]*lo,b[i]*hi;l+=min(x,y);h+=max(x,y)
  residual=[l-Q(1,2),h-Q(1,2)]
  if l==h==Q(1,2):lead=3 if T[k]['order']>=3 else None
  elif h<Q(1,2)or l>Q(1,2):lead=2
  else:lead='2-or-3'
  # Exact relative coefficient storage cost compared with minmax repair;
  # if the anchor was exactly zero, adding an implicit nonzero coefficient
  # is excluded from the previous relative minimax problem.
  intervals=[tuple(map(Q,d['sourceInterval']))for d in f['brackets']]
  invalidZero=any(lo==hi==0 and v for v,(lo,hi)in zip(be,intervals))
  if invalidZero:cost=None
  else:
   costs=[relative_cost(v,lo,hi,Q(2)**(-q))for v,(lo,hi)in zip(be,intervals)]
   cost=[str(max(x[i]for x in costs))for i in (0,1)]
  C[str(q)]={'nearestConsistencyResidual':str(sum(b)-1),
    'implicitAnchor':str(be[0]),'implicitAnchorRepresentable':rn(be[0],q)==be[0],
    'addsNonzeroAtExactZeroAnchor':bool(invalidZero),'leadingDefectiveGradeThroughOrder':lead,
    'unchangedOrder2MomentResidualBounds':list(map(str,residual)),
    'normalizedRelativeCostBounds':cost,'balancedExists':bb is not None,
    'nearestNonzeroWeights':sum(bool(v)for v in b),
    'correctionNonzeroWeights':sum(bool(v)for v in b[1:])}
  ww={'direct':b,'centered':be}
  if bb is not None:ww['balanced']=bb
  S[q]=(A,b,ww,U)
 TAB[k]=(r320,r384,S);ALG[k]={'formats':C,'family':B[k]['family'],'group':B[k]['group'],'order':B[k]['order']}
 Domain.value.cache_clear()
gzipwrite('algebraic-profile.json.gz',ALG)
print('frozen methods',len(TAB),'formats',len(TAB)*len(QS),flush=True)
a.cache.mkdir(parents=True,exist_ok=True)
version=hashlib.sha256(Path(__file__).read_bytes()+Path('output.py').read_bytes()+json.dumps(I,sort_keys=True).encode()+json.dumps(USE,sort_keys=True).encode()).hexdigest()
OUT=[]
for m in MODELS:
 mid=m['id'];f=a.cache/(mid+'.json.gz');t0=time.monotonic()
 if f.exists():
  z=load_file(f)
  if z.get('version')==version:OUT.append(z['data']);print(mid,'resumed',flush=True);continue
 P0=Program(m);rows=[];checks=[];missing=[];archived0=archived1=0
 for i,s in enumerate(m['states']):
  y=tuple(map(Q,s['y']));Yq={q:tuple(rn(v,q)for v in y)for q in QS}
  for j,h in enumerate(map(Q,m['steps'])):
   ref=REF[mid][i,j];truth=tuple(Q(a)-b for a,b in zip(ref['endpoint'],y));endpoint=tuple(map(Q,ref['endpoint']))
   for k,(intended,intended384,S)in TAB.items():
    key=mid,k,i,j
    old=OLD.get(key)
    s0=safe_stages(m,P0,*intended,y,h,320)
    if s0 is None or s0[-1]:
     if old is not None:assert old['intendedInvalidStages']
     for q in S:missing.append((k,i,j,q,'invalid intended stages'))
     continue
    delta=direct(s0[0],intended[1],s0[2],320)
    if old is not None:assert not old['intendedInvalidStages']
    for q,(A,b,ww,U)in S.items():
     r=old['format'].get(str(q))if old else None;rb=BR.get((*key,q));row={'method':k,'state':i,'step':j,'bits':q,'channels':{}}
     ch=row['channels'];x=safe_stages(m,P0,A,b,y,h,320)
     if x is not None and not x[-1]:
      d=high_out(x,ww,320);v={z:compare0(m,w,delta)for z,w in d.items()};ch['coefficient']=v
      if r is not None and not r['bad'][0]:assert near(v['direct'],r['coefficient']);archived0+=1
      if rb is not None and 'coefficient'in rb:
       assert near(v['balanced'],rb['coefficient'][1]);archived1+=1
      # Compare exact effective coefficient identity independently using
      # high-evaluation stages and a rational output combination.
      de=x[0][0];err=max(abs(Q(d['centered'][l])-Q(d['direct'][l])+Q(h)*(sum(b)-1)*Q(w))for l,w in enumerate(de))
      assert err<Q(1,10**75)*(1+max(map(abs,map(Q,d['centered']))))
      if i==0 and j in (0,2):
       z=safe_stages(m,P0,A,b,y,h,384);assert z is not None and not z[-1]
       p=high_out(z,ww,384);diff=max(compare0(m,p[z],d[z])for z in d)
       assert diff<1e-75*(1+absnorm(m,d['centered']))
       checks.append({'method':k,'state':i,'step':j,'bits':q,'precisionReplayDifference':diff})
      if U:
       mx=interval_max(P0,A,ww['centered'],U,y,h,d['centered']);assert mx<1e-75*(1+max(abs(float(v))for v in y))
       row['isolatedTapExactIncrementBound']=mx
     else:
      if r is not None:assert r['bad'][0]
     yq=Yq[q];xs=safe_stages(m,P0,A,b,yq,h,320);xq=safe_stages(m,P0,A,b,yq,h,q)
     if xs is not None and xq is not None and not xs[-1] and not xq[-1]:
      K,xx,hq,_=xq;ideal=high_out(xs,ww,320);applied={v:direct(K,z,hq,q)for v,z in ww.items()if v!='centered'}
      applied['centered'],pre=centered(K,b,hq,q)
      with g.context(precision=q):
       out={v:tuple(a+x for a,x in zip(xx,z))for v,z in applied.items()}
      ch['arithmetic']={v:compare0(m,z,ideal[v])for v,z in applied.items()}
      ch['totalIncrement']={v:compare0(m,z,truth)for v,z in applied.items()}
      ch['storedTotal']={v:compare0(m,z,endpoint)for v,z in out.items()}
      iz=safe_stages(m,P0,*intended,yq,h,320)
      if iz is not None and not iz[-1]:
       inter=direct(iz[0],intended[1],iz[2],320)
       ch['combinedRoundingAtStoredInput']={v:compare0(m,z,inter)for v,z in applied.items()}
      if r is not None and not any(r['bad'][1:3]):
       for n in ('arithmetic','totalIncrement','storedTotal'):assert near(ch[n]['direct'],r[n]);archived0+=1
      if rb is not None:
       for n in ('arithmetic','totalIncrement','storedTotal','combinedRoundingAtStoredInput'):
        if n in rb and n in ch:assert near(ch[n]['balanced'],rb[n][1]);archived1+=1
      # Exact rational formation-only reference using the actual q-bit
      # stage slopes. Check independent forward error bounds for every
      # component, and exact final scaling/addition with dyadic h.
      e0={v:fixed_slopes(m,K,(b if v=='centered'else ww[v]),hq,q,z,(pre if v=='centered'else None))for v,z in applied.items()}
      ch['outputFormation']={v:compare0(m,z,e0[v]['ideal'])for v,z in applied.items()}
      ch['outputExcessBeyondCorrectRounding']={v:compare0(m,z,e0[v]['correct'])for v,z in applied.items()}
      ch['absoluteTermScale']={v:absnorm(m,e0[v]['sumAbsoluteTerms'])for v in applied}
      row['componentCounts']={v:[e0[v]['correctComponents'],e0[v]['components']]for v in e0}
      row['differenceCounts']=[e0['centered'][z]for z in ('exactDifferences','sterbenzDifferences','differenceCount')]
      row['preFinalCorrectionError']=absnorm(m,e0['centered']['preFinalCorrectionError'])
     else:
      if r is not None:assert any(r['bad'][1:3])
     rows.append(row)
  print(mid,i,'records',len(rows),'missing',len(missing),'archived checks',archived0,archived1,'seconds',round(time.monotonic()-t0,1),flush=True)
 z={'id':mid,'rows':rows,'checks':checks,'missing':missing,'archivedBaselineChecks':archived0,'archivedBalancedChecks':archived1}
 OUT.append(z);gzipwrite(f,{'version':version,'data':z})
gzipwrite('observations.json.gz',OUT)
Path('input-hashes.json').write_text(json.dumps(I,sort_keys=True,indent=1)+'\n')
Path('design.json').write_text(json.dumps({'methods':USE,'models':[m['id']for m in MODELS],
 'states':6,'steps':3,'formats':list(QS),'scope':'All distinct literal catalog tableaux, every precision; no new ODE formulations. Direct stage computation and RNE A fixed across output variants. Centered output with natural first stage anchor; balanced prior exact minimax b where certified. Powers-of-two step sizes; MPFR separate operation RNE.'},sort_keys=True,indent=1)+'\n')
