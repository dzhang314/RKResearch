"""Certified flow nodes, signed formal local defect and no-fit work prediction."""
import argparse,sys,time,math,json,hashlib,importlib.util
from pathlib import Path
import gmpy2 as G
from gmpy2 import mpq as Q
from flint import arb,arb_poly,arb_series,fmpq,fmpq_poly,ctx
import design as d
p=argparse.ArgumentParser();p.add_argument('--repo',required=True,type=Path);p.add_argument('--models',required=True,type=Path);p.add_argument('--model',nargs='*');a=p.parse_args()
R=a.repo.resolve();B=a.models.resolve();M,S,D,H=d.inputs(R,B)
assert d.read(d.L/'design.json')==D and d.read(d.L/'input-hashes.json')==H
sp=importlib.util.spec_from_file_location('benign_reference_program',B/'program.py');v=importlib.util.module_from_spec(sp);sp.loader.exec_module(v);Program=v.Program
for x in (R/'erk-accuracy-canonical-conditioning-empirical',R/'erk-accuracy-scalar-minimax-profile',R/'erk-accuracy-external-exact-high-orders'):
 sys.path.insert(0,str(x))
from catalog import catalog
from conditioning import Domain
ctx.prec=d.FORMAL_BITS;ctx.cap=max(x['order']for x in S.values())+2
T,HH=catalog(R);d.dump(d.L/'catalog-source-hashes.json',HH)
TB={}
for k in d.METHODS:
 z=T[k];assert (z['order'],z['family'])==(S[k]['order'],S[k]['family'])
 dom=Domain(z);TB[k]=dom.numbers(z['table']);Domain.value.cache_clear()
def cv(x):
 if isinstance(x,arb):return x
 return arb(fmpq(str(Q(x))))
def box(x,r):
 x=cv(x);r=abs(cv(r));return x+arb(0,r.upper())
def bounds(x):return tuple(Q(str(v.fmpq()))for v in (x.lower(),x.upper()))
def mid(x):return float(x.mid())
def radius(x):return float(x.rad())
def upper(x):return float(x.upper())
def relwidth(x):
 l,h=bounds(x)
 return float((h-l)/l)if l>0 else None
def round_up(q):
 with G.context(precision=128,round=G.RoundUp):return Q(G.mpfr(q))
def rms_arb(x):
 # Exact rational component ball endpoints, then outward Arb sqrt.
 lo=hi=Q(0)
 for s in x:
  a,b=bounds(s);lo+=(Q(0)if a<=0<=b else min(abs(a),abs(b)))**2;hi+=max(abs(a),abs(b))**2
 return cv(lo/len(x)).union(cv(hi/len(x))).sqrt()
def formal(P,A,b,t,y,N,mode='series'):
 # Compute the augmented autonomous step polynomial in h, not
 # enumerate the grade-(p+1) trees. State dimension excludes clock for
 # the physical residual but time is advanced with the same A.
 Q0=lambda x:fmpq(str(Q(x)))
 if mode=='series':
  const=lambda x:arb_series([cv(x)],prec=N+1);x=arb_series([0,1],prec=N+1);cut=lambda v:v
 elif mode=='poly':
  const=lambda x:arb_poly([cv(x)]);x=arb_poly([0,1]);cut=lambda v:v.truncate(N+1)
 elif mode=='exact':
  const=lambda x:fmpq_poly([Q0(x)]);x=fmpq_poly([0,1]);cut=lambda v:v.truncate(N+1)
 else:raise ValueError(mode)
 f=P.evaluator(const);z=tuple(map(const,(*y,t)));K=[]
 for row in A:
  Y=list(z)
  for j,a in enumerate(row):
   if (a.is_zero()if isinstance(a,arb)else a==0):continue
   q=const(a)
   for i,v in enumerate(K[j]):Y[i]+=x*q*v
  K.append(tuple(cut(v)for v in f(Y[-1],Y[:-1]))+(const(1),))
 out=list(z)
 for j,a in enumerate(b):
  if (a.is_zero()if isinstance(a,arb)else a==0):continue
  q=const(a)
  for i,v in enumerate(K[j]):out[i]+=x*q*v
 return [cut(v)for v in out]
def simpson(v,H):
 n=len(v)-1;assert n>=2 and n%2==0
 return cv(H)/(3*n)*sum(((1 if i in (0,n) else 4 if i%2 else 2)*a for i,a in enumerate(v)),arb(0))
refs={z['id']:z for z in d.read(B/'references.json.gz')};path=[];pred=[];valid=[]
for m in M:
 mid0=m['id']
 if a.model and mid0 not in a.model:continue
 now=time.monotonic();P=Program(m);T0=Q(m['horizon']);h=T0/d.PATH_INTERVALS;y=tuple(map(Q,m['states'][0]));rad=Q(0)
 NODES=[{'tick':0,'time':'0','state':list(map(str,y)),'radiusUpper':'0'}]
 for i in range(d.PATH_INTERVALS):
  y1,rad,c=P.advance(i*h,y,h,rad0=rad,N=48,bits=d.FORMAL_BITS)
  y=tuple(map(Q,y1))
  NODES.append({'tick':i+1,'time':str((i+1)*h),'state':list(map(str,y)),'radiusUpper':str(round_up(rad)),
                'guardLower':c['guardLower'],'growthExponent':c['growthExponent']})
 old=refs[mid0]['globalReference'];assert Q(old['horizon'])==T0
 oldrad=Q(old['certificates'][-1]['radiusUpper']);diff=max(abs(x-Q(z))for x,z in zip(y,old['endpoint']));assert diff<=rad+oldrad
 path.append({'id':mid0,'nodes':NODES,'endpointOverlapGap':float(diff),'oldRadiusUpper':str(oldrad)})
 print(mid0,'reference path',len(NODES),'radius',float(rad),'old radius',float(oldrad),'sec',round(time.monotonic()-now,2),flush=True)
 out={};checks=[];max_lower=0.;clock_checks=0;principal_no_zero=0
 for k in d.METHODS:
  p=S[k]['order'];N=p+1;A,b=TB[k];res=[];norms=[];Dnodes=[]
  for v in NODES:
   t=cv(v['time']);y=tuple(box(x,v['radiusUpper'])for x in v['state'])
   X=P.series(t,y,arb(1),N,cv);U=formal(P,A,b,t,y,N)
   for i,row in enumerate(X):
    for j in range(1,p+1):
     w=U[i][j]-row[j];assert w.contains(0),(mid0,k,v['tick'],i,j,str(w));max_lower=max(max_lower,upper(abs(w)))
   for j in range(1,N+1):
    # The augmented clock is exactly integrated by the intended
    # consistent tableau (within algebraic enclosures).
    w=U[-1][j]-(1 if j==1 else 0);assert w.contains(0);clock_checks+=1
   r=tuple(U[i][N]-row[N]for i,row in enumerate(X));rms=rms_arb(r);norms.append(rms)
   if rms.lower()>0:
    principal_no_zero+=1;z=(rms/(2**p)).root(N);Dnodes.append(z)
   else:Dnodes.append(None)
   res.append({'node':v['tick'],'signedLocalCoefficient':list(map(mid,r)),'maxComponentRadius':max(map(radius,r)),
               'physicalRMS':mid(rms),'rmsRadius':radius(rms),'rmsRelativeWidth':relwidth(rms)})
   if v['tick']==0:
    # Independent polynomial-object route at every frozen initial state.
    V=formal(P,A,b,t,y,N,'poly')
    for i,row in enumerate(X):
     for j in range(1,N+1):assert U[i][j].overlaps(V[i][j]),(mid0,k,i,j)
    ck={'method':k,'arbSeriesVsPolynomial':'all physical coefficients through p+1 overlap'}
    if T[k]['kind']=='rational':
     # In these two families obtain an exact rational polynomial replay
     # at the exact (possibly nondyadic) initial state. This is a true
     # algebraic equality at every lower grade, not just interval overlap.
     AA,bb=T[k]['table'];yr=tuple(map(Q,m['states'][0]));W=formal(P,AA,bb,Q(0),yr,N,'exact')
     Z=P.series(Q(0),yr,Q(1),N,Q)
     for i,row in enumerate(Z):
      for j in range(1,p+1):assert Q(str(W[i][j]))==row[j],(mid0,k,i,j)
      exact=Q(str(W[i][N]))-row[N];assert r[i].contains(cv(exact))
     ck['exactRational']='all lower grades exact; principal vector contained'
    checks.append(ck)
  z={'order':p,'usedStages':S[k]['usedStages'],'nodes':res,'resolved':all(w is not None for w in Dnodes)}
  if z['resolved']:
   I=simpson(Dnodes,T0);J=simpson(Dnodes[::2],T0)
   cost=(3*z['usedStages']-1)*I*cv(Q(10,9));coarse=(3*z['usedStages']-1)*J*cv(Q(10,9))
   z.update(integral64=mid(I),integral32=mid(J),integral64Radius=radius(I),simpsonRefinementRelativeDifference=mid(abs(I-J)/I),
            workScale=mid(cost),workScaleNodeRadius=radius(cost),coarseWorkScale=mid(coarse),
            predictedActualRHS={str(e):mid(cost*2**e)for e in d.K})
  out[k]=z
  print(mid0,k,'predicted',z.get('predictedActualRHS'),'refine',z.get('simpsonRefinementRelativeDifference'),'secs',round(time.monotonic()-now,2),flush=True)
 pred.append({'id':mid0,'methods':out});valid.append({'id':mid0,'formalChecks':checks,'maxLowerGradeResidualUpper':max_lower,
           'clockCoefficientChecks':clock_checks,'nonzeroPrincipalNodeCount':principal_no_zero,
           'potentialPrincipalNodeCount':len(NODES)*len(d.METHODS)})
 d.wr(d.L/'flow-paths.json.gz',path);d.wr(d.L/'predictions.json.gz',pred);d.dump(d.L/'formal-validation.json',valid)
assert a.model or len(pred)==len(M)
if not a.model:
 files=('flow-paths.json.gz','predictions.json.gz','formal-validation.json','catalog-source-hashes.json')
 (d.L/'PREDICTION-FREEZE.sha256').write_text(''.join(d.digest(d.L/f)+'  '+f+'\n'for f in files))
 print('FROZEN SIGNED PREDICTION',d.digest(d.L/'PREDICTION-FREEZE.sha256'),flush=True)
