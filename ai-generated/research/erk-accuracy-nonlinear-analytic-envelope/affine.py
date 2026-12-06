#!/usr/bin/env python3
"""Certified exact-increment-relative affine envelope; reuse archived numerator intervals."""
import argparse,sys,hashlib
from pathlib import Path
p0=argparse.ArgumentParser(add_help=False);p0.add_argument('--repo',type=Path,required=True);a0,_=p0.parse_known_args()
P0=a0.repo/'erk-accuracy-linear-relative-envelope';src=P0/'replay.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='a0762549b92ccf7471ef46f82a5991ce29d6e339755e2a421a6938e41cfa7803'
assert hashlib.sha256((P0/'observations.json.gz').read_bytes()).hexdigest()=='d3427505c09dc27572842fd3041b1384c1a7d98504e2c4e19c3734537240fffb'
# Reuse the pinned earlier independent interval/Bernstein definitions,
# not its numerical solves. The cut is a unique, checked source boundary.
s=src.read_text();marker='E={};cacheR={};now=time.monotonic()';assert s.count(marker)==1
exec(compile(s.split(marker)[0],str(src),'exec'),globals())
old=json.load(gzip.open(P0/'observations.json.gz','rt'));assert len(old['observations'])==3672
orig=old['envelopes'];ctx.prec=448
def quotient_polys(z,a,r):
 # Avoid the removable zero at z=0 even for a tangent disk.
 # N=(R-exp)/z, D=(exp-1)/z, entire. D has no zero in |z|<2π.
 Rcoef=z['R'];M=max(len(Rcoef),z['linearOrder']+1)+56
 C=[(Rcoef[k+1]if k+1<len(Rcoef)else arb(0))-cv(ratinv(k+1))for k in range(M+1)]
 C[:z['linearOrder']]=[arb(0)]*z['linearOrder']
 D=[cv(ratinv(k+1))for k in range(M+1)]
 h=abs(a)+r;t=expo_tail(h,M+1)/h
 C=shifted(C,a,r);D=shifted(D,a,r)
 if not a:C=C[z['linearOrder']:]
 C=C+[arb(0)]*(len(D)-len(C));assert len(C)==len(D)
 sc=max(map(upabs,C));sd=max(map(upabs,D));assert sc>0 and sd>0
 return bern_modulus([x/cv(sc)for x in C]),bern_modulus([x/cv(sd)for x in D]),sc,sd,t/sc,t/sd
def lowmag(x,t):return max(Q(0),lo(safe_sqrt(max(Q(0),x)))-t)
def highmag(x,t):return hi(safe_sqrt(max(Q(0),x)))+t
def ratio_max(B,C,tn,td):
 def point(b,c):return lowmag(lo(b),tn)/highmag(hi(c),td)
 best=point(B[0],C[0]);where=Q(0)
 if point(B[-1],C[-1])>best:best=point(B[-1],C[-1]);where=Q(1)
 H=[];uid=0;count=0
 def push(B,C,a,b):
  nonlocal uid
  d=lo(safe_sqrt(max(Q(0),min(lo(x)for x in C))))
  # Equal-degree Bernstein numerator and denominator. With every
  # denominator coefficient positive, P/Q is a convex combination
  # of the *paired* coefficient ratios (not separate extrema).
  if d<=td:u=None
  else:
   q2=max(max(Q(0),hi(x))/lo(y)for x,y in zip(B,C))
   u=(hi(safe_sqrt(q2))+tn/d)/(1-td/d)
  if u is None or u>best:
   heapq.heappush(H,(0 if u is None else 1,Q(0)if u is None else -u,uid,B,C,a,b));uid+=1
 push(B,C,Q(0),Q(1))
 while H:
  flag,neg,*_=H[0]
  if flag and -neg<=best+max(best,Q(1,10**10))*Q(1,10**9):break
  _,_,_,B,C,a,b=heapq.heappop(H)
  L,R,p=split(B);l,r,q=split(C);m=(a+b)/2;x=point(p,q)
  if x>best:best=x;where=m
  push(L,l,a,m);push(R,r,m,b);count+=1
  assert count<20000,(float(best),flag,float(-neg))
 U=max(best,-H[0][1]if H else best);assert best>0
 return best,U,where,count
def certify(z,a,r):
 B,C,sc,sd,tn,td=quotient_polys(z,a,r)
 l,u,t,i=ratio_max(B,C,tn,td);l*=sc/sd;u*=sc/sd
 x=2*t-1;w=acb(cv(a+r*x),cv(r)*cv(1-x*x).sqrt());P=evaluate_R(z['R'],w)
 if w.is_zero():F=arb(0)
 else:F=abs((P-w.exp())/(w.exp()-1))
 wl,wu=bnd(F);assert wu>=l and wl<=u
 l=max(l,wl);assert l>0 and u>=l and (u-l)/l<=Q(1,10**8)
 return {'bounds':pair(l,u),'relativeWidth':float((u-l)/l),'subdivisions':i,
         'argRealCos':str(x),'witnessBounds':pair(wl,wu)}
QENV={};seen={}
for k,z in TT.items():
 rr=z['RExactIntervals'];key=tuple(rr)if all(a==b for a,b in rr)else None
 if key is not None and key in seen:x=seen[key]
 else:
  x={str(a)+','+str(r):certify(z,a,r)for a,r in [(Q(0),r)for r in RADII]+[(Q(-1),Q(1))]}
  if key is not None:seen[key]=x
 QENV[k]=x;print('quotient',k,'max width',max(v['relativeWidth']for v in x.values()),flush=True)
# Earlier numerator intervals are reused verbatim; evaluate only
# method-independent true displacement and initial norm ratios.
sp=importlib.util.spec_from_file_location('locked_affine_systems',R/'erk-accuracy-measures-domain-holdout'/'systems.py');mod=importlib.util.module_from_spec(sp);sp.loader.exec_module(mod)
def qcast(x):return Q(x.numerator,x.denominator)
def vec(A):return tuple(A[j,0]for j in range(A.nrows()))
rat={};zero=[];norms=old['normCertificates']
for name,dom,h0,T0,starts in mod.specs:
 if name not in MATRICES:continue
 M=tuple(tuple(map(qcast,row))for row in mod.LINEAR[name]);n=len(M);u=Q(norms[name]['normBounds'][1])
 for r in RADII:
  Z=arb_mat([[cv(r*v/u)for v in row]for row in M]);Exp=Z.exp()
  for idx,y in enumerate(starts):
   Y=arb_mat([[cv(qcast(v))]for v in y]);d=norm_ball(vec(Exp*Y-Y));q=norm_ball(vec(Y))
   if lo(d)<=0:zero.append((name,str(r),idx));continue
   rat[name,str(r),idx]=q/d
obs=[];checked=overlap=0
for x in old['observations']:
 if x['method']not in TT:continue
 key=(x['model'],x['radius'],x['state'])
 if key not in rat:continue
 i=interval(*map(Q,x['absolute']))*rat[key];l,u=bnd(i)
 U=Q(QENV[x['method']]['0,'+x['radius']]['bounds'][1]);assert l<=U,(key,x['method'])
 checked+=1;overlap+=u>U
 obs.append(dict(x,incrementRelative=pair(l,u)))
def ext(x):return x['group'] in ('published','published-radical','exact-nearby','standard-reference')
def score(x,k):
 v=orig[x['method']];r=Q(x['radius']);z=v['envelopes']['0,'+x['radius']]
 if k=='chain':return midpoint(v['leadingAbsBounds'])*float(r**v['linearOrder'])
 if k=='L1':return midpoint(z['absolute']['coefficientL1'])
 if k=='L2':return midpoint(z['absolute']['circleL2'])
 if k in ('absolute','relative'):return midpoint(z[k]['bounds'])
 if k=='increment':return midpoint(QENV[x['method']]['0,'+x['radius']]['bounds'])
 if k=='equal':return 1.
 raise ValueError(k)
def skill(rows):
 B=collections.defaultdict(lambda:collections.defaultdict(lambda:collections.defaultdict(list)));om=collections.Counter()
 for x in rows:B[x['domain']][x['model']][(x['radius'],x['state'],x['order'])].append(x)
 blocks={}
 for dom,m in B.items():
  A={}
  for mid,z in m.items():
   w=[]
   for k,xx in z.items():
    a=[]
    for x,y in itertools.combinations(xx,2):
     if x['family']==y['family']:om['sameFamily']+=1;continue
     l,u=map(Q,x['incrementRelative']);v,t=map(Q,y['incrementRelative'])
     if min(l,v)<=0 or not(u<v or t<l):om['overlapOrTie']+=1;continue
     a.append((x,y))
    if a:w.append(a)
   if w:A[mid]=w
  if A:blocks[dom]=A
 out={}
 for k in ('equal','chain','L1','L2','absolute','relative','increment'):
  d=s=c=0.;N=0
  for dom,m in blocks.items():
   for mid,g in m.items():
    for v in g:
     w=1/(len(blocks)*len(m)*len(g)*len(v))
     for x,y in v:
      a=math.log(midpoint(x['incrementRelative'])/midpoint(y['incrementRelative']));b=math.log(score(x,k)/score(y,k))
      d+=w*a*a;s+=w*(a-b)**2;c+=w*(1 if a*b>0 else .5 if a*b==0 else 0);N+=1
  out[k]={'pairRatioSkill':1-s/d if d else None,'concordance':c if N else None,'pairs':N}
 return {'scores':out,'omitted':dict(om)}
S={}
for r in RADII:
 for group in ('all','external','external5-8','external9-12'):
  x=[v for v in obs if v['radius']==str(r)and (group=='all'or ext(v))and (group!='external5-8'or 5<=v['order']<=8)and (group!='external9-12'or v['order']>=9)]
  S[str(r)+'-'+group]=skill(x)
  if group=='external':
   for mid in MATRICES:S[str(r)+'-external-omit-'+mid]=skill([v for v in x if v['model']!=mid])
def qt(x):
 z=sorted(x);return [z[0],z[int(.1*(len(z)-1))],statistics.median(z),z[int(.9*(len(z)-1))],z[-1]]
slack={str(r):qt([midpoint(x['incrementRelative'])/score(x,'increment')for x in obs if ext(x)and x['radius']==str(r)])for r in RADII}
summ={'methods':len(TT),'certificates':sum(len(x)for x in QENV.values()),
 'maxRelativeWidth':max(z['relativeWidth']for x in QENV.values()for z in x.values()),
 'maxSubdivisions':max(z['subdivisions']for x in QENV.values()for z in x.values()),
 'archivedNumeratorReuseCount':len(obs),'actualBoundChecks':checked,'actualBoundOverlap':overlap,
 'zeroDisplacements':zero,'slackExternal':slack,'skills':S}
result={'envelopes':QENV,'referenceNormRatios':{json.dumps(k):outball(v)for k,v in rat.items()},
 'summary':summ}
raw=json.dumps(result,sort_keys=True,separators=(',',':'),allow_nan=False).encode()
print('RESULT SHA256',hashlib.sha256(raw).hexdigest(),flush=True)
print('SUMMARY',json.dumps({k:v for k,v in summ.items()if k!='skills'}),flush=True)
for k,v in S.items():
 if '-omit-'not in k:print('SKILL',k,json.dumps(v),flush=True)
for k in ('RK4','3/8','Dormand-Prince 5','Stepanov10','RKResearchERK11-min17','Feagin12-nearby','RKResearchERK12-upper20'):
 if k in QENV:print('EXAMPLE',k,[midpoint(v['bounds'])for v in QENV[k].values()],flush=True)
if args.out:
 with gzip.GzipFile(args.out,'wb',mtime=0)as f:f.write(raw)

# Append after the main quotient replay; independent direct complex samples.

N=over=0
for k,z in TT.items():
 for a,r in [(Q(0),r)for r in RADII]+[(Q(-1),Q(1))]:
  U=Q(QENV[k][str(a)+','+str(r)]['bounds'][1])
  for j in range(32):
   t=arb.pi()*2*j/32;w=acb(cv(a)+cv(r)*t.cos(),cv(r)*t.sin())
   if w.is_zero():f=arb(0)
   else:f=abs((evaluate_R(z['R'],w)-w.exp())/(w.exp()-1))
   assert lo(f)<=U;over+=hi(f)>U;N+=1
print('DIRECT QUOTIENT BOUNDARY CHECKS',N,'overlaps',over,flush=True)
