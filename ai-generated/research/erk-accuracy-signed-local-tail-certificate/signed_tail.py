#!/usr/bin/env python3
"""No-tree signed formal coefficient tail certification on frozen polynomial IVPs."""
import argparse,collections,gzip,hashlib,importlib.util,itertools,json,math,statistics,sys,time
from pathlib import Path
import gmpy2 as G
from gmpy2 import mpq as Q
from flint import arb,arb_poly,fmpq,ctx

PIN={
'erk-accuracy-memory-electrodiffusion-holdout/program.py':'bd10dc72098574b4e2faed47d4ed64f6f44f424b1e0421036f63972c425a62d6',
'erk-accuracy-canonical-conditioning-empirical/conditioning.py':'0b9e233a648d7eaf82e79ce0931272e8003bf6219abffc9d5e8d0bc9b2c73ae5',
'erk-accuracy-canonical-conditioning-empirical/catalog.py':'fa857641c98b2eb6c860154219402c5129721fe716a5be63370a66beb0ed7400',
'erk-accuracy-scalar-minimax-profile/scalar-input-hashes.json':'eac197a57cae1aaf2a8df06cda1f270ae74cfc5842244304b411994014d5167e',
'erk-accuracy-memory-electrodiffusion-holdout/catalog.json':'873722c90afa4b1dad4a6dddb56bfae1f6c003485ec3414aa432b2a687729f18',
'erk-accuracy-memory-electrodiffusion-holdout/local-observations.json.gz':'d8175cc6ddcbfdf681670d021557f3fc0c03cf1b21cdd0922fd95a4191c8f581',
'erk-accuracy-memory-electrodiffusion-holdout/methods.json':'55438505fd3d2472cead9a3beff56344318d48ca6911ac49f15a7a132efd9829',
'erk-accuracy-memory-electrodiffusion-holdout/references.json.gz':'2426d12289926501dbfe4cdfba256c2161933aae7102b8abcac48b58742bbfc2',
}

ALIAS={'Classical RK4':'RK4','Three-eighths RK4':'3/8'}
DEPTHS=(0,1,2,4,6,8,12)
def module(name,path):
 s=importlib.util.spec_from_file_location(name,path);x=importlib.util.module_from_spec(s);s.loader.exec_module(x);return x
def read(p):
 return json.load(gzip.open(B/p,'rt')) if p.endswith('.gz') else json.loads((B/p).read_text())
def configure(repo,pilot=False,models=None):
 global R,B,ROOT,MP,T,HASHES,MS,MODELS,REF,OBS,MAXN,TAB,Domain
 R=Path(repo).resolve();ctx.prec=448
 B=R/'erk-accuracy-memory-electrodiffusion-holdout';ROOT=R/'erk-accuracy-canonical-conditioning-empirical'
 for k,v in PIN.items():assert hashlib.sha256((R/k).read_bytes()).hexdigest()==v,k
 for k in (ROOT,R/'erk-accuracy-scalar-minimax-profile',R/'erk-accuracy-external-exact-high-orders'):
  sys.path.insert(0,str(k))
 from catalog import catalog
 from conditioning import Domain
 MP=module('locked_polynomial_program',B/'program.py')
 T,HASHES=catalog(R);ctx.prec=448
 MS={x['id']:x for x in read('methods.json')}
 MODELS=read('catalog.json');REF={x['id']:x for x in read('references.json.gz')}
 OBS={x['id']:{(r['method'],r['state'],r['div']):r for r in x['observations']}for x in read('local-observations.json.gz')}
 assert len(MS)==52 and len(MODELS)==5
 if pilot:
  MS={k:MS[k]for k in ('Classical RK4','Three-eighths RK4','Butcher 5','HeHuangQD12','Feagin12-nearby','Ono12')}
  MODELS=MODELS[:2]
 if models:
  assert set(models)<={m['id']for m in MODELS}
  MODELS=[m for m in MODELS if m['id']in models]
 MAXN=max(z['order']for z in MS.values())+max(DEPTHS)
 TAB=tables()
def cv(x):
 return x if isinstance(x,arb) else arb(fmpq(str(Q(x))))
def ep(x):return Q(str(x.fmpq()))
def lo(x):return ep(x.lower())
def hi(x):return ep(x.upper())
def up(x):
 assert x.is_finite(),str(x)
 return x.upper()
def absup(x):return up(abs(x))
def summ(xs):return sum(xs,arb(0))
def psum(xs):return sum(xs,arb_poly([]))
def norm1(xs):return up(summ(absup(x)for x in xs))
def nrm2(v,rms=True):
 l=u=Q(0)
 for x in v:
  a,b=lo(x),hi(x);l+=(Q(0)if a<=0<=b else min(abs(a),abs(b)))**2;u+=max(abs(a),abs(b))**2
 k=len(v) if rms else 1
 return max(Q(0),lo(cv(l/k).sqrt())),hi(cv(u/k).sqrt())
def abs_interval(a,b):
 assert a<=b
 return cv(a).union(cv(b))
def outward(x,upper):
 assert x>=0
 f=float(x)
 if not math.isfinite(f):return None
 if upper and Q(f)<x:f=math.nextafter(f,math.inf)
 if not upper and Q(f)>x:f=math.nextafter(f,0.)
 if not math.isfinite(f):return None
 assert (Q(f)>=x if upper else Q(f)<=x)
 return f
def pair(a,b):
 assert 0<=a<=b
 return [outward(a,False),outward(b,True)]
def halo(bounds,tail):
 assert tail>=0
 a,b=bounds
 return max(Q(0),a-tail),b+tail
def mass(v,r,first=0,integrated=False):
 # Actual coefficient norm in l1, at |u|=r. Use positive sums.
 d=max(map(len,v),default=0);w=cv(r)
 return up(summ(norm1(p[k]for p in v)*w**k/(k+1 if integrated else 1)for k in range(first,d)))
def at(v,r):return tuple(p(cv(r))for p in v)
def difference(v,w):return tuple(a-b for a,b in zip(v,w))
def poly_sum(A,X,d):
 return tuple(psum(cv(a)*v[k]for a,v in zip(A,X)if not a.is_zero())for k in range(d))

def derivative_profile(m,y):
 # Exact induced l1 multilinear tensor norms; no estimated Jacobian.
 n=m['dimension'];clock=any(n in mon for row in m['monomials']for c,mon in row if Q(c))
 x=tuple(y)+((Q(0),)if clock else ())
 rows=list(m['monomials'])+([ [('1',[])] ]if clock else[])
 d=len(rows);D=[collections.defaultdict(lambda:[Q(0)]*d)for i in range(4)]
 for i,row in enumerate(rows):
  for c,mon in row:
   c=Q(c);mon=tuple(mon);a=collections.Counter(mon)
   if not c:continue
   assert len(mon)<=3 and all(j<d for j in mon)
   for k in range(len(mon)+1):
    for v in {tuple(sorted(u))for u in itertools.combinations(mon,k)}:
     b=collections.Counter(v);z=c
     for j,m0 in a.items():
      z*=math.prod(range(m0-b[j]+1,m0+1))*x[j]**(m0-b[j])
     D[k][v][i]+=z
 der=[max((sum(map(abs,v))for v in dk.values()),default=Q(0))for dk in D]
 F=der[0];assert F>0
 L=min(lo(cv(F/der[k]).root(k))for k in range(1,4)if der[k])
 assert L>0 and all(der[k]*L**k<=F for k in range(1,4))
 return F,L,tuple(der),clock
class Field:
 def __init__(self,m,y,H,maxn=None):
  self.m=m;self.n=m['dimension'];self.H=H;self.y=tuple(y)
  self.F,self.L,self.der,self.clock=derivative_profile(m,y)
  self.base=self.y+((Q(0),)if self.clock else())
  self.d=len(self.base)
  self.prog=MP.Program(m)
  self.fball=self.prog.evaluator(cv)
  self.fpoly0=self.prog.evaluator(lambda x:arb_poly([cv(x)]))
  self.g=[cv(x)/math.factorial(k)for k,x in enumerate(self.der)]
  self.A=[arb_poly([cv(x)])for x in self.base]
  # Exact rational coefficient recurrence for this frozen polynomial field.
  a=self.prog.series(Q(0),self.y,H,MAXN if maxn is None else maxn,Q)
  self.Y=tuple(arb_poly([cv(x)for x in v[1:]]) .left_shift(1)for v in a)
  if self.clock:self.Y+=(arb_poly([0,cv(H)]),)
  assert all(p[0].is_zero() for p in self.Y)
 def fpoly(self,X):
  U=tuple(a+b for a,b in zip(self.A,X));clock=U[-1]if self.clock else arb_poly([])
  K=self.fpoly0(clock,U[:self.n])
  return K+((arb_poly([1]),)if self.clock else())
 def eval(self,X):
  U=tuple(cv(a)+b for a,b in zip(self.base,X));clock=U[-1]if self.clock else arb(0)
  K=self.fball(clock,U[:self.n])
  return K+((arb(1),)if self.clock else())
 def gdiff(self,S,delta):
  if delta.is_zero():return arb(0)
  # Positive factorized difference g(S+delta)-g(S), avoiding cancellation.
  a=self.g;return up(delta*(a[1]+a[2]*(2*S+delta)+a[3]*(3*S*S+3*S*delta+delta*delta)))
 def gp(self,S):return up(self.g[1]+2*self.g[2]*S+3*self.g[3]*S*S)
 def scalarpoly(self,X):
  # Coefficient-wise norm majorant, before substitution.
  S=arb_poly([norm1(v[k]for v in X)for k in range(max(map(len,X)))])
  a=self.g
  return a[0]+S*(a[1]+S*(a[2]+a[3]*S))
 def flow_data(self,N):
  Y=tuple(p.truncate(N+1)for p in self.Y);D=self.fpoly(Y)
  Z=tuple(cv(self.H)*p.integral()for p in D)
  # Independent signed check of integral recursion, coefficients 0..N.
  assert all((a[k]-b[k]).contains(0)for a,b in zip(Y,Z)for k in range(N+1))
  return Y,Z,D
 def flow_tail(self,flow,N,r):
  Y,Z,D=flow;h=self.H*r;rho=h*self.F/self.L;assert 0<rho<1
  S=mass(Y,r);V=up(cv(h)*mass(D,r,N,integrated=True))
  W=up(-cv(self.L)*cv(1-rho).log())
  U=up(cv(self.L*rho**(N+1)/(Q(N+1)*(1-rho))))
  # S+true omitted mass <= total W, and <= S+U.
  bound=min(W,up(S+U));gamma=up(cv(h)*self.gp(bound)/(N+2))
  E=U
  if hi(gamma)<1:E=min(U,up(V/(1-gamma)))
  eta=up(cv(h)*self.gdiff(S,E)/(N+2))
  return E,eta,gamma,U,V

def tables():
 out={}
 for k,m in MS.items():
  z=T[ALIAS.get(k,k)];assert z['order']==m['order']
  dom=Domain(z);A,b=dom.numbers(z['table'])
  A=tuple(tuple(cv(a)for a in x)for x in A);b=tuple(map(cv,b))
  assert len(A)==len(b)==m['stages'] and all(len(a)<=i or all(x.is_zero()for x in a[i:])for i,a in enumerate(A))
  out[k]=(tuple(x[:i]for i,x in enumerate(A)),b)
  Domain.value.cache_clear()
 return out
def stages(F,A,N):
 X=[];K=[]
 for row in A:
  P=tuple((cv(F.H)*x.left_shift(1)).truncate(N+1)for x in poly_sum(row,K,F.d))
  X.append(P);K.append(tuple(x.truncate(N)for x in F.fpoly(P)))
 return X
def direct(F,A,b,h):
 K=[]
 for row in A:
  X=tuple(cv(h)*summ(a*v[k]for a,v in zip(row,K)if not a.is_zero())for k in range(F.d))
  K.append(F.eval(X))
 return tuple(cv(h)*summ(a*v[k]for a,v in zip(b,K)if not a.is_zero())for k in range(F.d))
def enrich(F,A,b,X,N,p,flow):
 P=[tuple(x.truncate(N+1)for x in v)for v in X]
 K=[F.fpoly(v)for v in P]
 G=[F.scalarpoly(v)for v in P]
 Z=tuple(cv(F.H)*x.left_shift(1)for x in poly_sum(b,K,F.d))
 Y,Yplus,D=flow
 err=tuple(x-y for x,y in zip(Z,Yplus))
 # Actual enriched error polynomial has exact coefficients through N+1.
 assert all(v[j].contains(0)for v in err for j in range(p+1))
 # Input premise: every intended method has certified order >= p.
 # Its first p signed error coefficients are exactly zero.
 err=tuple(arb_poly([arb(0)]*(p+1)+[v[j]for j in range(p+1,len(v))])for v in err)
 return P,K,G,err
def stage_tails(F,A,b,data,N,r,scalar=False):
 P,K,G,err=data;h=F.H*r;s=len(A)
 eps=[];pert=[]
 for i,row in enumerate(A):
  S=mass(P[i],r);delta=up(cv(h)*summ(absup(a)*v for a,v in zip(row,eps)))
  tail=mass((G[i],),r,N)if scalar else mass(K[i],r,N)
  d=F.gdiff(S,delta);pert.append(d);eps.append(up(tail+d))
 return up(cv(h)*summ(absup(a)*v for a,v in zip(b,eps))),up(cv(h)*summ(absup(a)*v for a,v in zip(b,pert)))
def bound_with_tail(F,v,tail):
 n=nrm2(v[:F.n]);e=hi(up(tail/cv(F.n).sqrt()))
 return halo(n,e)
def flow_point(F,flow,flowtail,r,actualRK):
 V=at(flow[1],r);E,eta,gamma,U,T=flowtail
 return bound_with_tail(F,difference(actualRK,V),eta),bound_with_tail(F,V,eta)
def interval_check(inner,outer):
 a,b=inner;c,d=outer
 assert a<=d and c<=b,('disjoint verified actual interval',float(a),float(b),float(c),float(d))
 return c<=a and b<=d
def norm_ratio(a,b):
 return float(a/b) if b>0 else None

def observe(F,m,state,refs):
 H=F.H;d=F.n
 rr={r:refs[state,r]for r in (1,2,4)}
 FLOW={N:F.flow_data(N)for N in sorted({z['order']+dep for z in MS.values()for dep in DEPTHS})}
 FT={(N,div):F.flow_tail(flow,N,Q(1,div))for N,flow in FLOW.items()for div in rr}
 out=[];checks=collections.Counter()
 for k,meta in MS.items():
  p=meta['order'];A,b=TAB[k];X=stages(F,A,p+max(DEPTHS))
  RK={div:direct(F,A,b,H/div)for div in rr}
  ACT={};DISP={}
  for div,t in rr.items():
   radius=Q(t['certificate']['radiusUpper'])
   exact=tuple(abs_interval(Q(x)-y-radius,Q(x)-y+radius)for x,y in zip(t['endpoint'],F.y))
   ACT[div]=nrm2(difference(RK[div][:d],exact))
   DISP[div]=nrm2(exact)
   assert ACT[div][0]>0
   old=OBS[m['id']][k,state,div]
   v=float((ACT[div][0]+ACT[div][1])/2)
   checks['archiveRMSMatches']+=1
   assert abs(v/old['truncation']-1)<1e-11,('old signed local error mismatch',m['id'],k,state,div,v,old['truncation'])
  depthrows={div:[]for div in rr};tt=time.monotonic()
  for dep in DEPTHS:
   N=p+dep;flow=FLOW[N];data=enrich(F,A,b,X,N,p,flow)
   err=data[-1];low=tuple(x.truncate(N+1)for x in err)
   er1=tuple(x.truncate(p+2)for x in err)
   assert all(x[j].contains(0)for x in err for j in range(p+1))
   base=None
   for div in rr:
    r=Q(1,div);h=H*r;ft=FT[N,div];E,eta,gamma,U,V=ft
    stage,pert=stage_tails(F,A,b,data,N,r);stage0,pert0=stage_tails(F,A,b,data,N,r,True)
    coeffTail=up(stage+E);coeffTail0=up(stage0+U)
    # Joint enriched error polynomial combines signed cross-stage and
    # true-flow coefficients before taking magnitudes.
    richTail=up(pert+eta)
    combTail=up(mass(err,r,N+1)+richTail)
    simple=bound_with_tail(F,at(low,r),coeffTail)
    scalar=bound_with_tail(F,at(low,r),coeffTail0)
    combined=bound_with_tail(F,at(low,r),combTail)
    rich=bound_with_tail(F,at(err,r),richTail)
    point,disp=flow_point(F,flow,ft,r,RK[div])
    if div==1:base=richTail
    reused=bound_with_tail(F,at(err,r),up(base*cv(r**(N+2))))
    for name,z in (('scalar',scalar),('signedLow',simple),('combinedLow',combined),
         ('enriched',rich),('reused',reused),('directPoint',point)):
     checks[name+'Overlap']+=1;checks[name+'ContainsReference']+=int(interval_check(ACT[div],z))
    checks['displacementChecks']+=1;checks['displacementContainsReference']+=int(interval_check(DISP[div],disp))
    principal=nrm2(at(er1,r)[:d])
    old=OBS[m['id']][k,state,div]
    pv=Q(str(old['principal']))
    assert principal[0]>0 and abs(float((principal[0]+principal[1])/2/pv)-1)<1e-10
    checks['principalChecks']+=1
    if dep>=1:
     two=nrm2(at(tuple(x.truncate(p+3)for x in err),r)[:d]);tv=Q(str(old['twoGrade']))
     assert two[0]>0 and abs(float((two[0]+two[1])/2/tv)-1)<1e-10;checks['twoGradeChecks']+=1
    rel=None
    if disp[0]>0:
     rel=pair(rich[0]/disp[1],rich[1]/disp[0]);checks['relativeChecks']+=1
     z=(ACT[div][0]/DISP[div][1],ACT[div][1]/DISP[div][0])
     checks['relativeContainsReference']+=int(interval_check(z,(rich[0]/disp[1],rich[1]/disp[0])))
    # For all tail diagnostic ratios use exact outward upper values.
    rec={'depth':dep,'N':N,'scalar':pair(*scalar),'signedLow':pair(*simple),
       'combinedLow':pair(*combined),'enriched':pair(*rich),'reused':pair(*reused),
       'directPoint':pair(*point),'relative':rel,'displacement':pair(*disp),
       'gamma':float(hi(gamma)),
       'flowSignedOverUniversal':norm_ratio(hi(E),hi(U)),
       'flowEnrichedOverUniversal':norm_ratio(hi(eta),hi(U)),
       'stageSignedOverScalar':norm_ratio(hi(stage),hi(stage0)),
       'combinedTailOverSimple':norm_ratio(hi(combTail),hi(coeffTail)),
       'richTailOverSimple':norm_ratio(hi(richTail),hi(coeffTail)),
       'reusedTailOverRecomputed':norm_ratio(hi(base)*r**(N+2),hi(richTail)),
       'enrichedRelativeTailBound':outward(hi(richTail/cv(d).sqrt())/ACT[div][0],True),
       'directPointRelativeTailBound':outward(hi(eta/cv(d).sqrt())/ACT[div][0],True)}
    depthrows[div].append(rec)
   # end depths
  for div in rr:
   out.append({'id':m['id'],'domain':m['domain'],'state':state,'div':div,'method':k,
       'order':p,'family':meta['family'],'actual':pair(*ACT[div]),'displacement':pair(*DISP[div]),
       'rho':float(H/div*F.F/F.L),'depths':depthrows[div]})
 return out,checks
def quant(x):
 v=sorted(z for z in x if z is not None and math.isfinite(z))
 if not v:return None
 def q(t):
  f=(len(v)-1)*t;i=int(f);return v[i]+(f-i)*(v[min(i+1,len(v)-1)]-v[i])
 return {'n':len(v),'min':v[0],'median':q(.5),'p90':q(.9),'p99':q(.99),'max':v[-1]}
NAMES=('scalar','signedLow','combinedLow','enriched','reused','directPoint')
def ok(v,factor):
 l,h=v
 return l is not None and h is not None and l>0 and Q(h)<=factor*Q(l)
def summarize(rows):
 d={}
 for name in NAMES:
  d[name]={}
  for j,dep in enumerate(DEPTHS):
   v=[r['depths'][j][name]for r in rows]
   d[name][str(dep)]={'positiveLower':sum(a is not None and b is not None and a>0 for a,b in v),
         'finite':sum(b is not None for a,b in v),
         'factor2':sum(ok(a,Q(2))for a in v),'factor1p1':sum(ok(a,Q(11,10))for a in v),
         'factor1p01':sum(ok(a,Q(101,100))for a in v),'widthRatio':quant(b/a for a,b in v if a and b is not None)}
  minima=[next((x['depth']for x in r['depths']if ok(x[name],Q(101,100))),None)for r in rows]
  d[name]['minDepth1p01']={str(k):v for k,v in sorted(collections.Counter(minima).items(),key=lambda z:-1 if z[0]is None else z[0])}
 return d
def main():
 P=argparse.ArgumentParser()
 P.add_argument('--repo',required=True,type=Path)
 P.add_argument('--out',type=Path)
 P.add_argument('--pilot',action='store_true')
 P.add_argument('--models',nargs='+',help='Optional independent complete-model shards')
 args=P.parse_args();configure(args.repo,args.pilot,args.models)
 START=time.monotonic();ROWS=[];CHECKS=collections.Counter()
 for m in MODELS:
  startrow=len(ROWS);startchecks=CHECKS.copy()
  ref={(x['state'],x['div']):x for x in REF[m['id']]['local']}
  for i,y in enumerate(m['states']):
   F=Field(m,tuple(map(Q,y)),Q(m['h']));a,c=observe(F,m,i,ref)
   ROWS+=a;CHECKS+=c
   print(m['id'],'state',i,'rows',len(ROWS),'seconds',round(time.monotonic()-START,2),flush=True)
  modelrows=ROWS[startrow:];shard=(json.dumps(modelrows,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
  modelsummary=summarize(modelrows)
  print('model summary',json.dumps({'id':m['id'],'rows':len(modelrows),'SHA256':hashlib.sha256(shard).hexdigest(),'checks':dict(CHECKS-startchecks),
   'quality':{name:{dep:[v[dep]['finite'],v[dep]['positiveLower'],v[dep]['factor2'],v[dep]['factor1p1'],v[dep]['factor1p01']]for dep in map(str,DEPTHS)}for name,v in modelsummary.items()}},sort_keys=True,separators=(',',':')),flush=True)
 assert len(ROWS)==len(MODELS)*len(MS)*9
 summary={'rows':len(ROWS),'depths':list(DEPTHS),'checks':dict(CHECKS),'all':summarize(ROWS),
  'orders':{str(p):summarize([r for r in ROWS if r['order']==p])for p in sorted({r['order']for r in ROWS})},
  'models':{m['id']:summarize([r for r in ROWS if r['id']==m['id']])for m in MODELS},
  'diagnostics':{str(dep):{k:quant(r['depths'][j][k]for r in ROWS)for k in (
     'gamma','flowSignedOverUniversal','flowEnrichedOverUniversal','stageSignedOverScalar',
     'combinedTailOverSimple','richTailOverSimple','reusedTailOverRecomputed',
     'enrichedRelativeTailBound','directPointRelativeTailBound')}for j,dep in enumerate(DEPTHS)}}
 data={'pins':PIN,'methods':{'catalogHashes':HASHES,'metadata':MS},'summary':summary,'records':ROWS}
 raw=(json.dumps(data,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
 print('summary',json.dumps({'rows':summary['rows'],'checks':summary['checks'],
  'quality':{name:{k:v if not isinstance(v,dict) or k=='minDepth1p01'else [v['finite'],v['positiveLower'],v['factor2'],v['factor1p1'],v['factor1p01'],v['widthRatio']['median']if v['widthRatio']else None]for k,v in z.items()}for name,z in summary['all'].items()},
  'orders':{p:{name:{dep:v[dep]['factor1p01']for dep in map(str,DEPTHS)}for name,v in x.items()if name in ('enriched','directPoint','reused')}for p,x in summary['orders'].items()},
  'models':{p:{name:{dep:v[dep]['factor1p01']for dep in map(str,DEPTHS)}for name,v in x.items()if name in ('enriched','directPoint','reused')}for p,x in summary['models'].items()},
  'diagnostics':{dep:{k:[v['median'],v['p90'],v['max']]if v else None for k,v in x.items()}for dep,x in summary['diagnostics'].items()}},sort_keys=True,separators=(',',':')),flush=True)
 print('raw SHA256',hashlib.sha256(raw).hexdigest(),'uncompressed bytes',len(raw),'compressed bytes',len(gzip.compress(raw,mtime=0)),flush=True)
 if args.out:
  with gzip.GzipFile(filename=str(args.out),mode='wb',mtime=0)as f:f.write(raw)

if __name__=='__main__':main()
