#!/usr/bin/env python3
"""Certified scalar disk envelopes and frozen archived affine matrix replay.

Default: read-only computation, print compact summary. --out writes one
deterministic gzip JSON artifact in a caller-authorized directory.
No source edits or network access.
"""
import argparse,sys,math,itertools,json,gzip,hashlib,heapq,statistics,collections,importlib.util,time
from pathlib import Path
from functools import cache
import gmpy2 as G
from gmpy2 import mpq as Q
from flint import arb,acb,arb_mat,fmpq,fmpz_poly,ctx
P=argparse.ArgumentParser();P.add_argument('--repo',required=True,type=Path);P.add_argument('--out',type=Path);P.add_argument('--pilot',action='store_true');args=P.parse_args()
R=args.repo.resolve()
ROOT=R/'erk-accuracy-canonical-conditioning-empirical'
SOURCE={
 'erk-accuracy-canonical-conditioning-empirical/conditioning-scores.json.gz':'47db5e24947d397ed28922aa2558cc5f9db1537ed4528d5259ac7d1f77da9398',
 'erk-accuracy-canonical-conditioning-empirical/catalog.py':'fa857641c98b2eb6c860154219402c5129721fe716a5be63370a66beb0ed7400',
 'erk-accuracy-scalar-minimax-profile/scalar-input-hashes.json':'eac197a57cae1aaf2a8df06cda1f270ae74cfc5842244304b411994014d5167e',
 'erk-accuracy-measures-domain-holdout/systems.py':'be914301dc8e59bca30f8d7915e14e2628b4a6837e4314e4ea41026e273ce3ca'}
for k,v in SOURCE.items():assert hashlib.sha256((R/k).read_bytes()).hexdigest()==v,k
DATA=json.load(gzip.open(ROOT/'conditioning-scores.json.gz','rt'))
assert len(DATA)==68
# Resolve the sole ambiguous leading chain coefficient exactly in its
# previously certified algebraic coefficient field.
for x in (ROOT,R/'erk-accuracy-scalar-minimax-profile',R/'erk-accuracy-external-exact-high-orders'):sys.path.insert(0,str(x))
from catalog import catalog
T,H=catalog(R);z=T['Hairer10-nearby'];ring=z['ring'];A,b=z['table']
foo=[ring.one]*len(b)
for k in range(1,12):
 wt=ring.sum(ring.mul(a,x)for a,x in zip(b,foo))
 assert ring.sub(ring.scale(wt,math.factorial(k)),ring.one)==ring.zero
 foo=[ring.sum(ring.mul(a,x)for a,x in zip(row,foo))for row in A]
wt=ring.sum(ring.mul(a,x)for a,x in zip(b,foo))
assert ring.sub(ring.scale(wt,math.factorial(12)),ring.one)!=ring.zero
ctx.prec=448
RADII=(Q(1,4),Q(1),Q(4))
MATRICES=('RLC series','closed-loop servo','three-room heat network','non-normal transport cascade',
 'elastic spring chain','linearized integro-mode coupling','periodic heat 8','periodic upwind transport 8','semi-discrete wave')
def cv(x):
 if isinstance(x,arb):return x
 return arb(fmpq(str(Q(x))))
def bnd(x):
 return tuple(Q(str(v.fmpq()))for v in (x.lower(),x.upper()))
def lo(x):return Q(str(x.lower().fmpq()))
def hi(x):return Q(str(x.upper().fmpq()))
def interval(a,b):return cv(a).union(cv(b))
def upabs(x):return hi(abs(x))
def pair(a,b):return [str(a),str(b)]
def outball(x):return list(map(str,bnd(x)))
def midpoint(v):return float((Q(v[0])+Q(v[1]))/2)
def safe_sqrt(a):
 assert a>=0
 if not a:return arb(0)
 return cv(a).sqrt()
@cache
def ratinv(n):return Q(1,math.factorial(n))
@cache
def expo_tail(r,m):
 # Sum_{j>m} rho^j/j!, exact positive geometric tail bound.
 assert m>=0 and r<m+2
 return r**(m+1)*ratinv(m+1)/(1-r/Q(m+2))
def Rinfo(k,z):
 p=z['order'];rr=[tuple(map(Q,v))for v in z['rawProfiles']['R']]
 ell=11 if k=='Hairer10-nearby'else p
 for j in range(ell+1):
  a,b=rr[j];v=ratinv(j);assert a<=v<=b;rr[j]=(v,v)
 for j in range(ell+1,len(rr)+1):
  a,b=rr[j]if j<len(rr)else(Q(0),Q(0));c,d=a-ratinv(j),b-ratinv(j)
  if c==d==0:ell=j;continue
  assert not c<=0<=d,(k,j,c,d)
  v=(min(abs(c),abs(d)),max(abs(c),abs(d)));break
 while len(rr)>1 and rr[-1]==(0,0):rr.pop()
 return {'order':p,'linearOrder':ell,'leadingAbsBounds':list(map(str,v)),
         'R':tuple(interval(a,b)for a,b in rr),'RExactIntervals':rr,
         'family':z['family'],'group':z['group']}
TT={k:Rinfo(k,z)for k,z in DATA.items()}
if args.pilot:TT={k:TT[k]for k in ('RK4','3/8','Stepanov10','Feagin12-nearby','Hairer10-nearby','ERK11-weighted23')}
@cache
def cheb_powers(n):
 x=fmpz_poly([-1,2]);a=fmpz_poly([1]);L=[a]
 if n:L.append(x)
 for j in range(2,n+1):L.append(2*x*L[-1]-L[-2])
 return tuple(tuple(int(q)for q in p.coeffs())for p in L)
@cache
def bern_factors(m):
 return tuple(tuple(cv(Q(math.comb(i,j),math.comb(m,j)))for j in range(i+1))for i in range(m+1))
def bern_modulus(a):
 # |sum a_j w^j|^2 on |w|=1 equals this polynomial in
 # t=(Re w+1)/2. All a_j are real coefficient balls.
 m=len(a)-1;C=[]
 for n in range(m+1):C.append((1 if n==0 else 2)*sum((a[j]*a[j+n]for j in range(m+1-n)),arb(0)))
 v=[arb(0)for j in range(m+1)]
 for c,poly in zip(C,cheb_powers(m)):
  for i,k in enumerate(poly):v[i]+=c*k
 return [sum((v[j]*q for j,q in enumerate(rr)),arb(0))for rr in bern_factors(m)]
def split(b):
 l=[b[0]];r=[b[-1]];v=b
 while len(v)>1:
  v=[(a+w)/2 for a,w in zip(v,v[1:])];l.append(v[0]);r.append(v[-1])
 return l,list(reversed(r)),v[0]
def max_bern(b):
 # Bernstein convex-hull upper bound on each subinterval.
 # Exact dyadic subdivision; every interval decision compares rational
 # outward endpoints of certified Arb balls.
 best=lo(b[0]);where=Q(0)
 if lo(b[-1])>best:best=lo(b[-1]);where=Q(1)
 count=0;uid=0;heap=[]
 def push(v,a,b):
  nonlocal uid
  w=max(hi(x)for x in v)
  if w>best:
   heapq.heappush(heap,(-w,uid,v,a,b));uid+=1
 push(b,Q(0),Q(1))
 while heap:
  U=-heap[0][0]
  if U<=best+max(best,Q(1,10**6))*Q(1,10**9):break
  _,_,v,a,b=heapq.heappop(heap);l,r,c=split(v);m=(a+b)/2;x=lo(c)
  if x>best:best=x;where=m
  push(l,a,m);push(r,m,b);count+=1
  assert count<20000,('Bernstein subdivision limit',float(best),float(U))
 assert best>0
 U=max(best,-heap[0][0] if heap else best)
 return best,U,where,count
def shifted(Rcoef,a,r):
 n=len(Rcoef)-1
 return [cv(r**j)*sum((Rcoef[k]*math.comb(k,j)*cv(a**(k-j))for k in range(j,n+1)),arb(0))for j in range(n+1)]
def coeffs(z,a,r,kind):
 Rcoef=z['R'];q=shifted(Rcoef,a,r);D=len(q)-1;M=max(D,z['linearOrder']+1)+56
 if kind=='absolute':
  ea=cv(a).exp();C=[(q[k]if k<=D else arb(0))-ea*cv(r**k*ratinv(k))for k in range(M+1)]
  tail=hi(ea)*expo_tail(r,M)
 else:
  ea=cv(-a).exp();C=[]
  for k in range(M+1):
   v=ea*sum((q[j]*cv((-r)**(k-j)*ratinv(k-j))for j in range(min(k,D)+1)),arb(0))
   C.append(v-(1 if k==0 else 0))
  tail=hi(ea)*sum((upabs(v)*expo_tail(r,M-j)for j,v in enumerate(q)),Q(0))
 n=0
 if not a:
  n=z['linearOrder']+1
  assert all(v.contains(0)for v in C[:n])
  C=C[n:]
 return C,tail,n
def evaluate_R(Rcoef,z):
 a=acb(0)
 for w in reversed(Rcoef):a=a*z+w
 return a
def envelope(z,a,r,kind):
 t0=time.monotonic();C,tail,n=coeffs(z,a,r,kind)
 scale=max(map(upabs,C));assert scale>0
 B=bern_modulus([c/cv(scale)for c in C]);x,y,t,it=max_bern(B)
 L=max(Q(0),lo(safe_sqrt(x)*cv(scale))-tail);U=hi(safe_sqrt(y)*cv(scale))+tail
 # Independent certified circle witness from actual entire function,
 # not its truncated polynomial.
 real=2*t-1;imag=cv(1-real*real).sqrt();w=acb(cv(a+r*real),cv(r)*imag)
 P=evaluate_R(z['R'],w)
 f=abs(P-w.exp())if kind=='absolute'else abs(P*(-w).exp()-1)
 wl,wu=bnd(f);assert wu>=L and wl<=U
 L=max(L,wl);assert L>0 and U>=L
 assert (U-L)/L<=Q(1,10**8),(float(L),float(U),it)
 rec={'bounds':pair(L,U),'relativeWidth':float((U-L)/L),'tailBound':str(tail),'truncationTerms':len(C),
      'argRealCos':str(real),'witnessBounds':pair(wl,wu),'subdivisions':it}
 if not a and kind=='absolute':
  l1=sum((abs(v)for v in C),arb(0));v0,v1=bnd(l1)
  rec['coefficientL1']=pair(max(Q(0),v0),v1+tail)
  l2=norm_ball(C);v0,v1=bnd(l2)
  rec['circleL2']=pair(max(Q(0),v0-tail),v1+tail)
 return rec
def norm_ball(v):
 l=u=Q(0)
 for a in v:
  x,y=bnd(a);l+=(Q(0)if x<=0<=y else min(abs(x),abs(y)))**2;u+=max(abs(x),abs(y))**2
 return interval(l,u).sqrt()
E={};cacheR={};now=time.monotonic()
for k,z in TT.items():
 # Exact pointwise-equal rational stability polynomials share a
 # certificate. Do not infer identity from overlapping balls.
 rr=z['RExactIntervals'];key=tuple(rr)if all(a==b for a,b in rr)else None
 if key is not None and key in cacheR:out=cacheR[key]
 else:
  out={}
  for a,r in [(Q(0),r)for r in RADII]+[(Q(-1),Q(1))]:
   out[str(a)+','+str(r)]={kind:envelope(z,a,r,kind)for kind in ('absolute','relative')}
  if key is not None:cacheR[key]=out
 E[k]={'order':z['order'],'linearOrder':z['linearOrder'],'leadingAbsBounds':z['leadingAbsBounds'],'family':z['family'],'group':z['group'],'envelopes':out}
 print('envelopes',k,'elapsed',round(time.monotonic()-now,2),flush=True)
# Frozen archived models, same mathematical matrices and original starts.
sp=importlib.util.spec_from_file_location('locked_affine_systems',R/'erk-accuracy-measures-domain-holdout'/'systems.py');mod=importlib.util.module_from_spec(sp);sp.loader.exec_module(mod)
def qcast(x):return Q(x.numerator,x.denominator)
def positive_definite(A):
 # Exact symmetric Schur elimination, no pivot needed for SPD.
 A=[list(r)for r in A];d=len(A)
 for j in range(d):
  w=A[j][j]
  if w<=0:return False
  for i in range(j+1,d):
   for k in range(i,d):
    x=A[i][k]-A[i][j]*A[k][j]/w;A[i][k]=x;A[k][i]=x
 return True
def norm_upper(M):
 n=len(M);S=[[sum(M[k][i]*M[k][j]for k in range(n))for j in range(n)]for i in range(n)]
 a=Q(0);b=Q(1)+max(sum(map(abs,r))for r in S);assert b>=1
 def pd(x):return positive_definite([[x*x*int(i==j)-S[i][j]for j in range(n)]for i in range(n)])
 assert pd(b) and not pd(a)
 while b-a>Q(1,2**90):
  c=(a+b)/2
  if pd(c):b=c
  else:a=c
 assert pd(b) and not pd(a)
 return a,b
def vec(A):return tuple(A[j,0]for j in range(A.nrows()))
def max_degree():return max(len(z['R'])for z in TT.values())-1
observations=[];norms={};n_bound=0;near_boundary=0
for name,dom,h0,T0,starts in mod.specs:
 if name not in MATRICES or (args.pilot and name not in ('non-normal transport cascade','RLC series')):continue
 M=tuple(tuple(map(qcast,row))for row in mod.LINEAR[name]);n=len(M);a,b=norm_upper(M)
 norms[name]={'normBounds':pair(a,b),'domain':dom,'dimension':n}
 X=[arb_mat([[cv(qcast(v))]for v in y])for y in starts];inorm=[norm_ball(vec(x))for x in X];I=arb_mat([[int(i==j)for j in range(n)]for i in range(n)])
 for r in RADII:
  Z=arb_mat([[cv(r*v/b)for v in row]for row in M]);P=[I]
  for j in range(max_degree()):P.append(P[-1]*Z)
  Exp=Z.exp();truth=[Exp*v for v in X];tnorm=[norm_ball(vec(x))for x in truth]
  for k,z in TT.items():
   A=arb_mat(n,n)
   for c,V in zip(z['R'],P):A+=c*V
   ens=E[k]['envelopes']['0,'+str(r)]
   for idx,x in enumerate(X):
    v=A*x-truth[idx];e=norm_ball(vec(v));rel=e/tnorm[idx];ab=e/inorm[idx]
    boundsR,boundsA=bnd(rel),bnd(ab)
    for typ,(l,u)in (('relative',boundsR),('absolute',boundsA)):
     maxU=Q(ens[typ]['bounds'][1]);assert l<=maxU,(name,k,str(r),idx,typ,float(l),float(maxU))
     n_bound+=1;near_boundary+=u>maxU
    observations.append({'model':name,'domain':dom,'state':idx,'radius':str(r),'method':k,'order':z['order'],
                         'family':z['family'],'group':z['group'],'relative':pair(*boundsR),'absolute':pair(*boundsA)})
 print('affine',name,'observations',len(observations),'seconds',round(time.monotonic()-now,2),flush=True)
def ext(x):return x['group'] in ('published','published-radical','exact-nearby','standard-reference')
def pred(x,k):
 e=E[x['method']];r=Q(x['radius']);z=e['envelopes']['0,'+x['radius']]
 if k=='chain':return midpoint(e['leadingAbsBounds'])*float(r**(e['linearOrder']+1))
 if k=='L1':return midpoint(z['absolute']['coefficientL1'])
 if k=='L2':return midpoint(z['absolute']['circleL2'])
 if k in ('relative','absolute'):return midpoint(z[k]['bounds'])
 if k=='equal':return 1.
 raise ValueError(k)
def skill(rows):
 # Equal domain/model/radius/state/order-block weights, equal pairs
 # inside blocks. Censor interval-overlapping actual error pairs;
 # tied stability polynomials provide no evidence about ranking.
 tmp=collections.defaultdict(lambda:collections.defaultdict(lambda:collections.defaultdict(list)))
 omitted=collections.Counter()
 for x in rows:tmp[x['domain']][x['model']][(x['radius'],x['state'],x['order'])].append(x)
 D={}
 for dom,models in tmp.items():
  DD={}
  for mid,blocks in models.items():
   B=[]
   for key,zz in blocks.items():
    q=[]
    for x,y in itertools.combinations(zz,2):
     if x['family']==y['family']:omitted['sameFamily']+=1;continue
     a,b=map(Q,x['relative']);c,d=map(Q,y['relative'])
     if min(a,c)<=0:omitted['zeroOrUnresolved']+=1;continue
     if not(b<c or d<a):omitted['overlapOrExactTie']+=1;continue
     q.append((x,y))
    if q:B.append(q)
   if B:DD[mid]=B
  if DD:D[dom]=DD
 out={}
 for k in ('equal','chain','L1','L2','absolute','relative'):
  s=t=c=0.;count=0
  for dom,models in D.items():
   for mid,B in models.items():
    for block in B:
     w=1/(len(D)*len(models)*len(B)*len(block))
     for x,y in block:
      a=math.log(midpoint(x['relative'])/midpoint(y['relative']));b=math.log(pred(x,k)/pred(y,k))
      s+=w*(a-b)**2;t+=w*a*a;c+=w*(1 if a*b>0 else .5 if a*b==0 else 0);count+=1
  out[k]={'pairRatioSkill':1-s/t if t else None,'pairConcordance':c if count else None,'comparisons':count}
 return {'scores':out,'omitted':dict(omitted)}
S={}
for r in RADII:
 for external in (False,True):
  x=[z for z in observations if z['radius']==str(r)and (not external or ext(z))]
  key=str(r)+'-'+('external'if external else'all');S[key]=skill(x)
  for mid in sorted(norms):S[key+'-omit-'+mid]=skill([z for z in x if z['model']!=mid])
for external in (False,True):
 S['all-radii-'+('external'if external else'all')]=skill([z for z in observations if not external or ext(z)])
allenv=[e for z in E.values()for a in z['envelopes'].values()for e in a.values()]
summary={'methods':len(TT),'envelopeCertificates':len(allenv),'maxRelativeEnclosureWidth':max(v['relativeWidth']for v in allenv),
 'maxBernsteinSubdivisions':max(v['subdivisions']for v in allenv),'archivedMatrixStructures':len(norms),'observations':len(observations),'boundInequalityChecks':n_bound,'boundOverlapChecks':near_boundary,'skills':S}
result={'sourceHashes':SOURCE,'envelopes':E,'normCertificates':norms,'observations':observations,'summary':summary}
raw=json.dumps(result,sort_keys=True,separators=(',',':'),allow_nan=False).encode()
print('RESULT SHA256 (uncompressed JSON)',hashlib.sha256(raw).hexdigest(),flush=True)
print('SUMMARY',json.dumps({k:v for k,v in summary.items()if k!='skills'}),flush=True)
for k,s in S.items():
 if '-omit-'not in k:print('SKILL',k,json.dumps(s),flush=True)
for k in ('1/4-external','1-external','4-external'):
 v=[s['scores']['relative']['pairRatioSkill']for name,s in S.items()if name.startswith(k+'-omit-')and s['scores']['relative']['pairRatioSkill']is not None]
 if v:print('RELATIVE OMIT RANGE',k,min(v),max(v),flush=True)
if args.out:
 with gzip.GzipFile(args.out,'wb',mtime=0)as f:f.write(raw)
