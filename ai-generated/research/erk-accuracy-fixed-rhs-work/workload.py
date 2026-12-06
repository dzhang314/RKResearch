"""Frozen fixed-RHS-work design and exact previously registered model interfaces."""
import json,gzip,hashlib,sys,importlib.util
from pathlib import Path
L=Path(__file__).resolve().parent
METHOD_NAMES=(
 # Same-stability-polynomial p4 reference and independent conventional p5.
 'RK4','3/8','Butcher 5','Cash-Karp 5','Dormand-Prince 5','Bogacki-Shampine 5',
 # Independent p6 equal-R pair, plus two distinct constructions.
 'Butcher 6','Dormand-Prince 65 (6)','Verner 65 (6)','Golden6',
 # External independent algebraic/rational p7-p10 pedigrees.
 'Butcher7','TanYam7','Verner 7','Curtis8','Shanks8','TsitPap8',
 'Sharp9','Tsitouras9','Curtis10','Feagin10','Ono10','HeHuangQD10','Stepanov10',
 # Minimum-stage and naturally same-R p11 control; exact p12 pedigrees.
 'RKResearchERK11-min17','ERK11-signed25','ERK11-weighted23',
 'Feagin12-nearby','Ono12','HeHuangQD12','RKResearchERK12-upper20')
BUDGETS=(64,256,1024);FORMATS=(24,53);HIGH=256;HI2=320
NATIVE_SELECTION={
 'noncommuting-linear-time':'1/4','ou-second-moment':'1/4',
 'coupled-modal-beam':'1/8','cattaneo-thermal-flux-memory':'1/4'}
def read(p):return json.load(gzip.open(p,'rt'))if str(p).endswith('.gz')else json.load(open(p))
def wr(p,x):
 with gzip.GzipFile(p,'wb',mtime=0)as f:f.write(json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
def dump(p,x):Path(p).write_text(json.dumps(x,sort_keys=True,indent=1,allow_nan=False)+'\n')
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def import_at(name,path):
 spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def load(repo):
 global Q,G,ctx,arb,cv,Domain,GeoProgram,GeoValid,NCommon,GeoRef
 R=Path(repo);GEO=R/'erk-accuracy-geometric-continuum-holdout';NAT=R/'erk-accuracy-ieee-hardware-roundoff';W=R/'erk-accuracy-canonical-conditioning-empirical'
 for p in (W,R/'erk-accuracy-scalar-minimax-profile',R/'erk-accuracy-external-exact-high-orders',GEO):sys.path.insert(0,str(p))
 from catalog import catalog
 from conditioning import Domain
 from scalar_profile import Q,cv
 import gmpy2 as G
 from flint import ctx,arb
 from models import Program as GeoProgram
 from sample import valid as GeoValid
 GeoRef=import_at('geometric_reference',GEO/'reference.py')
 NCommon=import_at('native_common_frozen',NAT/'common.py')
 T,H=catalog(R);T={k:T[k]for k in METHOD_NAMES}
 assert len(T)==len(METHOD_NAMES)==30 and all(T[k]['kind']in ('rational','algebra','enclosure')for k in T)
 # Reuse existing source bytes, not duplicate their model or method tables.
 for p in (
  W/'catalog.py',W/'conditioning.py',W/'conditioning-scores.json.gz',
  R/'erk-accuracy-scalar-minimax-profile'/'scalar-groups.json.gz',
  R/'erk-accuracy-tree-conditioning-empirical'/'cq-scores.json.gz',
  GEO/'models.json',GEO/'models.py',GEO/'sample.py',GEO/'core.py',GEO/'jets.py',GEO/'reference.py',GEO/'references.json.gz',
  NAT/'common.py',NAT/'design.json',NAT/'models.json',NAT/'methods.json'):
  H[str(p.relative_to(R))]=digest(p)
 models=[];refs={}
 for m in read(GEO/'models.json'):
  # Extra state frozen only for the small models; no count inflation.
  ids=[0,5]if m['dimension']<=8 else [0]
  models.append(dict(m,sourceBlock='geometric-continuum',stateIDs=ids,horizon=m['steps'][0],
                     domain=m['domain'],weights=[1,2,1,1,2,1]if m['id']=='spd-affine-geodesic'else[1]*m['dimension']))
 for m in read(GEO/'references.json.gz'):
  for z in m['references']:
   if z['step']==0:refs[(m['id'],z['state'])]=z
 for n in NCommon.MODELS:
  if n['id']not in NATIVE_SELECTION:continue
  p=NCommon.PROGS[n['index']];timed=p.has_time
  states=[]
  for s in n['states']:
   y=list(s['y'])+([s['t']]if timed else[]);states.append({'y':y})
  # Explicit time is a state with derivative one. This fixes a single
  # autonomous representation and preserves c=A*1 even after conversion.
  m={'id':n['id'],'sourceBlock':'native-polynomial','domain':n['broad_domain'],
     'horizon':NATIVE_SELECTION[n['id']],'stateIDs':[0,16],'dimension':p.d+timed,
     'nativeIndex':n['index'],'explicitClock':timed,'states':states,'weights':[1]*p.d+([0]if timed else[])}
  models.append(m)
 assert len(models)==9 and sum(len(m['stateIDs'])for m in models)==16
 return R,T,models,refs,H

class NativeField:
 def __init__(self,m):
  self.p=NCommon.PROGS[m['nativeIndex']];self.clock=m['explicitClock']
 def evaluator(self,F):
  p=self.p;clock=self.clock;t0=F(0);one=F(1)
  if clock:return lambda y:tuple(p.calc(y[-1],y[:-1],F))+(one,)
  return lambda y:tuple(p.calc(t0,y,F))
def field(m):return GeoProgram(m)if m['sourceBlock']=='geometric-continuum'else NativeField(m)
def valid(m,y):
 if m['sourceBlock']=='geometric-continuum':return bool(GeoValid(m,y))
 return True # native polynomial programs are defined for all real states.

def polynomial(p,clock=False):
 """Exact polynomial extraction from the archived pure arithmetic program."""
 def combine(a,b,sign=1):
  r=dict(a)
  for k,v in b.items():r[k]=r.get(k,Q(0))+sign*v
  return {k:v for k,v in r.items()if v}
 def prod(a,b):
  r={}
  for k,v in a.items():
   for j,w in b.items():
    t=tuple(sorted(k+j));r[t]=r.get(t,Q(0))+v*w
  return {k:v for k,v in r.items()if v}
 out=[{(i,):Q(1)}for i in range(p.d)]+([{(p.d,):Q(1)}]if clock else[{}])
 for op,*arg in p.ops[p.d+1:]:
  if op=='const':r={():Q(arg[0])}
  elif op=='neg':r={k:-v for k,v in out[arg[0]].items()}
  else:
   a,b=(out[i]for i in arg)
   if op=='add':r=combine(a,b)
   elif op=='sub':r=combine(a,b,-1)
   elif op=='mul':r=prod(a,b)
   else:
    assert set(b)=={()}and b[()];r={k:v/b[()]for k,v in a.items()}
  out.append(r)
 R=[out[i]for i in p.outputs]+([{():Q(1)}]if clock else[])
 assert max(len(k)for row in R for k in row)<=3
 return R

def certify_polynomial(R,y,T,X):
 # Exact rational residual and Lipschitz-tube certificate for the Taylor
 # polynomial on scaled time [0,1]. No model-specific positivity premise.
 X=[list(map(Q,row))for row in X];N=len(X[0])-1;tube=Q(1,64)
 V={():[Q(1)]};V.update({(i,):row for i,row in enumerate(X)})
 for k in GeoRef.mons(R):V[k]=GeoRef.conv(V[k[:-1]],X[k[-1]])
 mag=[sum(map(abs,row))+tube for row in X]
 eta=lip=Q(0);start=max(abs(row[0]-v)for row,v in zip(X,y))
 for i,row in enumerate(R):
  res=[Q(0)]*(3*N+1);Li=Q(0)
  for j in range(N):res[j]=(j+1)*X[i][j+1]
  for k,c in row.items():
   for j,v in enumerate(V[k]):res[j]-=T*c*v
   for a in range(len(k)):
    M=Q(1)
    for j in k[:a]+k[a+1:]:M*=mag[j]
    Li+=abs(T*c)*M
  eta=max(eta,sum(map(abs,res)));lip=max(lip,Li)
 # e^L <= 2^ceil(2L), rational exact majorant for L>=0.
 e=int(G.ceil(2*lip));rad=(start+eta)*Q(2)**e
 return [sum(row,Q(0))for row in X],rad,dict(degree=N,residualUpper=str(eta),lipUpper=str(lip),growthExponent=e)
def ref_native(m,state):
 y=tuple(map(Q,m['states'][state]['y']));T=Q(m['horizon']);P=NativeField(m)
 if m['explicitClock']:
  assert m['id']=='noncommuting-linear-time'
  ctx.prec=448;x,z,t=map(cv,y);h=cv(T);w=z*(2*h).exp()
  E=((x-t*z)*(-h).exp()+(t+h)*w,w,t+h)
  ends=[(Q(str(v.lower().fmpq())),Q(str(v.upper().fmpq())))for v in E]
  c=[(a+b)/2 for a,b in ends];rad=max((b-a)/2 for a,b in ends)
  # Independent polynomial residual tube will also check this analytic formula.
 else:c=rad=None
 R=polynomial(P.p,P.clock)
 for n in (40,56,72,96):
  X=GeoRef.series(R,y,T,n,384);a,b,z=certify_polynomial(R,y,T,X)
  if b<Q(1,10**54):break
 else:raise ArithmeticError(('reference tube too broad',m['id'],state,float(b)))
 assert b<Q(1,64)
 if c is not None:
  assert max(abs(x-v)for x,v in zip(a,c))<=b+rad
  z['alternateTaylorRadius']=str(b);z['kind']='analytic Arb and independent exact Taylor residual tube'
 else:c=a;rad=b;z['kind']='exact rational Taylor residual tube'
 return dict(endpoint=list(map(str,c)),radiusUpper=str(rad),radiusFloat=float(rad),**z)

def design(R,T,M):
 scores=read(R/'erk-accuracy-scalar-minimax-profile'/'scalar-groups.json.gz')
 return {'methods':[{'method':k,'order':T[k]['order'],'family':T[k]['family'],'group':T[k]['group'],
               'literalStages':scores[k]['stages'],'literalTableauHash':T[k]['literalTableauHash']}for k in METHOD_NAMES],
 'models':[{'id':m['id'],'sourceBlock':m['sourceBlock'],'domain':m['domain'],'dimension':m['dimension'],
     'states':m['stateIDs'],'horizon':m['horizon'],'physicalWeights':m['weights'],'explicitClock':m.get('explicitClock',False)}for m in M],
 'targetRHSBudgets':list(BUDGETS),'precisions':list(FORMATS),'referenceBits':HIGH,'checkReferenceBits':HI2,
 'workRule':'N=floor(W/live literal stage count), live count last nonzero output stage index+1; evaluate all preceding stages, no FSAL/reuse; report actual N*s. Uniform exact h=T/N. No adaptive step or method selection.',
 'storage':'Round stage/output coefficients and step once independently to nearest in MPFR wide exponent q; explicit time as state on nonautonomous model, no external accumulated clock. Starting state rounded separately. Direct Butcher separate operations, original stage order, skip zero entries.',
 'scope':'Prospective new fixed-work endpoint protocol, predeclared 30 exact ordinary formulas, nine previously registered benign equations, sixteen frozen state workloads. Includes same-R controls and minimal-stage witnesses; no new ODE structures or claim of population representativeness. No fit or aggregate score.'}
