"""Fixed RHS budget endpoint experiment, with five independently separated error channels."""
import argparse,json,gzip,math,time,hashlib
from pathlib import Path
import workload as w
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--model',nargs='*');p.add_argument('--method',nargs='*');p.add_argument('--cache',type=Path);a=p.parse_args()
R,T,MODELS,REF,H=w.load(a.repo);Q,G,ctx=w.Q,w.G,w.ctx
L=w.L
assert w.read(L/'design.json')==w.design(R,T,MODELS) and w.read(L/'input-hashes.json')==H
F={z['id']:z['references']for z in w.read(L/'references.json.gz')}
cache=a.cache or L/'cache';cache.mkdir(parents=True,exist_ok=True)
ctx.prec=448
def rn(x,q):
 with G.context(precision=q):return Q(G.mpfr(Q(x)))
def rounded(D,Z,q):
 A,b=Z;U={}
 if D.kind=='rational':return (tuple(tuple(rn(v,q)for v in row)for row in A),tuple(rn(v,q)for v in b)),U
 if D.kind=='algebra':return (tuple(tuple(D.ring.dyadic_round(v,q)for v in row)for row in A),tuple(D.ring.dyadic_round(v,q)for v in b)),U
 def r(x,i,j):
  l,h=(rn(v,q)for v in x)
  if l==h:return l
  assert l<=0<=h and max(abs(l),abs(h))<Q(1,10**190)and(i,j)==(11,10)
  U[i,j]=max(abs(l),abs(h));return Q(0)
 return (tuple(tuple(r(v,i,j)for j,v in enumerate(row))for i,row in enumerate(A)),tuple(r(v,len(b),j)for j,v in enumerate(b))),U
def used(T):return 1+max(i for i,v in enumerate(T[1])if v)
def maxabs(v):return max(map(abs,v))
def exact_diff(a,b):return tuple(Q(x)-Q(y)for x,y in zip(a,b))
def norm(m,v):
 with G.context(precision=384):
  d=sum(m['weights']);return float(G.sqrt(sum(G.mpfr(x)**2*z for x,z in zip(v,m['weights']))/d))
def norm_bounds(m,v):
 d=sum(m['weights']);s=sum(z*x*x for z,x in zip(m['weights'],v))/d
 with G.context(precision=128,round=G.RoundDown):lo=Q(G.sqrt(G.mpfr(s)))
 with G.context(precision=128,round=G.RoundUp):hi=Q(G.sqrt(G.mpfr(s)))
 return lo,hi
def interval(z):
 return Q(str(z.lower().fmpq())),Q(str(z.upper().fmpq()))
def magbounds(a,b):
 l,h=Q(a),Q(b)
 return (Q(0)if l<=0<=h else min(abs(l),abs(h)),max(abs(l),abs(h)))
def midpoint(v):return float((Q(v[0])+Q(v[1]))/2)
# Reuse prior exact principal and sensitivity data; freeze before solves.
C=w.read(R/'erk-accuracy-scalar-minimax-profile'/'scalar-groups.json.gz')
D=w.read(R/'erk-accuracy-canonical-conditioning-empirical'/'conditioning-scores.json.gz')
E=w.read(R/'erk-accuracy-tree-conditioning-empirical'/'cq-scores.json.gz')
TABLE={};SCORES={}
for k,z in T.items():
 dom=w.Domain(z);V={}
 for q in (w.HIGH,w.HI2,*w.FORMATS):V[q]=rounded(dom,z['table'],q)
 s=used(V[w.HIGH][0]);assert all(used(x[0])==s for x in V.values())
 # The exact R interval profile is sourced from the prior canonical study.
 r0=D[k]['rawProfiles']['R'];p=z['order'];lin=None;first=None
 for n in range(p+1,len(r0)+1):
  l,h=map(Q,r0[n])if n<len(r0)else(Q(0),Q(0))
  l,h=math.factorial(n)*l-1,math.factorial(n)*h-1
  if l==h==0:continue
  if l<=0<=h:
   if dom.kind=='algebra':
    ring=dom.ring;A,b=z['table'];f=[ring.one]*len(b)
    for j in range(n-1):f=[ring.sum(ring.mul(v,f[i])for i,v in enumerate(row))if hasattr(ring,'sum')else
      _sum_ring(ring,(ring.mul(v,f[i])for i,v in enumerate(row)))for row in A]
    wt=_sum_ring(ring,(ring.mul(x,y)for x,y in zip(b,f)));zz=ring.sub(ring.scale(wt,math.factorial(n)),ring.one)
    if zz==ring.zero:continue
    y=dom.value(zz);l,h=interval(y)
    if l<=0<=h:break
   else:break
  lin=n-1;first=list(map(str,magbounds(l,h)));break
 score={'order':p,'family':z['family'],'group':z['group'],'literalStages':C[k]['stages'],'usedStages':s,
    'principalRelativeMaxBounds':C[k]['relativeLinf'],'principalConventionalL2SquaredBounds':C[k]['conventionalL2Squared'],
    'linearOrder':lin,'firstLinearRelativeBounds':first,'linearProfile':r0,'formats':{}}
 for q in w.FORMATS:
  f=E[k]['rounding'][str(q)]
  score['formats'][str(q)]={'leadingGrade':f['firstDefiniteGrade'],
       'leadingRelativeBounds':f['leadingRelativeMax'],'leadingConventionalBounds':f['leadingConventionalMax'],
       'smallStepK0Squared':D[k]['format'][str(q)]['K0Squared'],'sumAbsB':D[k]['format'][str(q)]['sumAbsB']}
 TABLE[k]=V;SCORES[k]=score;w.Domain.value.cache_clear()
w.dump(L/'scores.json',SCORES)
# Same source-backed exact stability function on the affine moment model.
from flint import arb_mat,arb
def linear_replay(k,m,y,h,N,endpoint):
 if m['id']!='ou-second-moment':return None
 ctx.prec=416
 M=[[0,1,0,0,0,0],[-1,Q(-1,2),0,0,0,0],[0,0,0,2,0,0],
    [0,0,-1,Q(-1,2),1,0],[0,0,0,-2,-1,1],[0,0,0,0,0,0]]
 A=arb_mat([[w.cv(Q(v)*h)for v in row]for row in M]);Id=arb_mat([[int(i==j)for j in range(6)]for i in range(6)])
 coef=SCORES[k]['linearProfile'];P=arb_mat(6,6)
 for l,h0 in reversed(coef):P=P*A+w.cv(Q(l)).union(w.cv(Q(h0)))*Id
 Z=Id
 while N:
  if N&1:Z=Z*P
  N//=2
  if N:P=P*P
 out=Z*arb_mat([[w.cv(v)]for v in (*y,Q(1))])
 # Exact interval contains the intended affine-map value, with the
 # high-precision numerical reference independently compared.
 err=max(float(abs(out[i,0]-w.cv(Q(v))).upper())for i,v in enumerate(endpoint))
 assert err<1e-60*(1+maxabs(map(float,endpoint))),(k,m['id'],err)
 return err
def empty_margin():return {'checks':0,'rowMargins':0,'stateMargins':0,'zeroProducts':0,'minLog2SafetyMargin':None}
def merge_margin(A,B):
 for k in ('checks','rowMargins','stateMargins','zeroProducts'):A[k]+=B[k]
 v=B['minLog2SafetyMargin']
 if v is not None:A['minLog2SafetyMargin']=v if A['minLog2SafetyMargin']is None else min(A['minLog2SafetyMargin'],v)
def margin(x,upper,M):
 if not upper:M['zeroProducts']+=1;return True
 if not x:return False
 v=Q(x);gap=min(Q(G.next_above(x))-v,v-Q(G.next_below(x)))
 if not(2*upper<gap):return False
 q=float(G.log2(G.mpfr(gap/(2*upper))));m=M['minLog2SafetyMargin'];M['minLog2SafetyMargin']=q if m is None else min(q,m);return True
def integrate(m,P,Z,U,y,h,N,bits,with_margin=True):
 # Advance full states, no FSAL or pruning beyond terminal unused stages.
 M=empty_margin();work=0
 with G.context(precision=bits):
  F=G.mpfr;zero=F(0);h=F(h);x=tuple(F(v)for v in y);rhs=P.evaluator(F);d=len(y)
  last=used(Z);A=tuple(tuple((j,F(v))for j,v in enumerate(row)if v)for row in Z[0][:last])
  b=tuple((i,F(v))for i,v in enumerate(Z[1][:last])if v)
  B=F(max(U.values()))if U else None
  if U:assert set(U)=={(11,10)}
  def fail(code,n,i):return {'failure':code,'completedSteps':n,'stage':i,'rhsCalls':work,'margin':M}
  try:
   for n in range(N):
    K=[]
    for i,row in enumerate(A):
     z=[zero]*d
     for j,v in row:
      for l,g in enumerate(K[j]):z[l]=z[l]+v*g
     Y=tuple(v+h*g for v,g in zip(x,z))if row else x
     if B is not None and i==11:
      assert all(j<10 for j,v in row);M['checks']+=d
      for l,(v,g)in enumerate(zip(z,K[10])):
       ub=Q(F(Q(B)*abs(Q(g))))
       if not ub:M['zeroProducts']+=1;continue
       if v:
        if not margin(v,ub,M):return fail('unresolved-tiny-tap-row-rounding',n,i)
        M['rowMargins']+=1
       else:
        ub=Q(F(abs(Q(h))*ub))
        if not margin(x[l],ub,M):return fail('unresolved-tiny-tap-state-rounding',n,i)
        M['stateMargins']+=1
     if not w.valid(m,Y):return fail('invalid-model-stage',n,i)
     k=rhs(Y);work+=1
     if not all(G.is_finite(v)for v in k):return fail('nonfinite-slope',n,i)
     # Fixed emergency workload ceiling only to avoid enormous
     # intermediate integers in plainly divergent computations.
     if maxabs(k)>2**128:return fail('divergent-slope-guard',n,i)
     K.append(k)
    z=[zero]*d
    for j,v in b:
     for l,g in enumerate(K[j]):z[l]=z[l]+v*g
    x=tuple(v+h*g for v,g in zip(x,z))
    if not all(G.is_finite(v)for v in x):return fail('nonfinite-state',n,last)
    if maxabs(x)>2**128:return fail('divergent-state-guard',n,last)
    if not w.valid(m,x):return fail('invalid-model-state',n,last)
  except (ArithmeticError,ZeroDivisionError,ValueError):
   return fail('numeric-domain-exception',n,i)
  assert work==N*last
  return {'endpoint':x,'completedSteps':N,'rhsCalls':work,'margin':M}
def compact_status(r):return {k:v for k,v in r.items()if k!='endpoint'}
def evalmap(m,P,Z,U,y,h,N,bits):
 return integrate(m,P,Z,U,y,h,N,bits)
def error_record(m,truth,radius,vals,check=None):
 d={};sg={}
 pairs={'truncation':('I','truth'),'grid':('G','I'),'coefficient':('C','G'),'input':('S','C'),'arithmetic':('F','S'),'total':('F','truth')}
 for c,(x,y) in pairs.items():
  if x not in vals or y not in vals:continue
  e=exact_diff(vals[x],vals[y]);d[c]=norm(m,e);sg[c]=list(map(float,e))
 out={'errors':d,'signedErrors':sg}
 if all(k in d for k in pairs):
  V=[exact_diff(vals[x],vals[y])for c,(x,y)in pairs.items()if c!='total']
  total=exact_diff(vals['F'],truth);assert tuple(sum(col)for col in zip(*V))==total
  out['telescopingExact']=True
 for c in ('truncation','total'):
  if c in d:
   ix='I'if c=='truncation'else'F';lo,hi=norm_bounds(m,exact_diff(vals[ix],truth))
   out[c+'TrueReferenceBounds']=list(map(str,(max(Q(0),lo-radius),hi+radius)))
 if m.get('explicitClock'):
  out['clockErrors']={c:float(exact_diff(vals[x],vals[y])[-1])for c,(x,y)in pairs.items()if x in vals and y in vals}
 return out
# Version excludes selection flags so independently resumed per-model cache
# is valid for a full run only when the exact method set matches.
METHODS=[k for k in w.METHOD_NAMES if not a.method or k in a.method]
VERSION=hashlib.sha256(Path(__file__).read_bytes()+Path(w.__file__).read_bytes()+(L/'design.json').read_bytes()+
 (L/'references.json.gz').read_bytes()+(L/'scores.json').read_bytes()+json.dumps(METHODS).encode()).hexdigest()
OUT=[]
for m in MODELS:
 if a.model and m['id']not in a.model:continue
 f=cache/(m['id']+'.json.gz');now=time.monotonic()
 if f.exists():
  z=w.read(f)
  if z['version']==VERSION:OUT.append(z['data']);print(m['id'],'resumed',flush=True);continue
 P=w.field(m);Tspan=Q(m['horizon']);res=[];checks=[];MARG=empty_margin()
 for idx in m['stateIDs']:
  init=tuple(map(Q,m['states'][idx]['y']));ref=F[m['id']][str(idx)];truth=tuple(map(Q,ref['endpoint']));radius=Q(ref['radiusUpper'])
  yq={q:tuple(rn(v,q)for v in init)for q in w.FORMATS}
  for k in METHODS:
   V=TABLE[k];s=SCORES[k]['usedStages'];A0,U0=V[w.HIGH];A1,U1=V[w.HI2]
   for W in w.BUDGETS:
    N=W//s;assert N>=1;h=Tspan/N
    I=evalmap(m,P,A0,U0,init,h,N,w.HIGH);merge_margin(MARG,I['margin'])
    common={'method':k,'state':idx,'budget':W,'steps':N,'rhsCallsAtSuccess':N*s,'unusedBudget':W-N*s,'h':str(h)}
    if 'endpoint'in I and m['id']=='ou-second-moment':
     err=linear_replay(k,m,init,h,N,I['endpoint']);checks.append({'kind':'affineMapInterval','method':k,'state':idx,'budget':W,'differenceBound':err})
    if idx==m['stateIDs'][0] and W==w.BUDGETS[-1]:
     R0=evalmap(m,P,A1,U1,init,h,N,w.HI2);merge_margin(MARG,R0['margin'])
     if 'endpoint'in I and 'endpoint'in R0:
      x=norm(m,exact_diff(I['endpoint'],R0['endpoint']))
      assert x<1e-60*(1+norm(m,tuple(map(Q,R0['endpoint']))))
      checks.append({'kind':'intended256vs320','method':k,'state':idx,'budget':W,'differenceBound':x})
    for q in w.FORMATS:
     Aq,Uq=V[q];hq=rn(h,q)
     # Reuse mathematically identical map when conversion is exact.
     G0=I if hq==h else evalmap(m,P,A0,U0,init,hq,N,w.HIGH)
     C0=evalmap(m,P,Aq,Uq,init,hq,N,w.HIGH)
     S0=C0 if yq[q]==init else evalmap(m,P,Aq,Uq,yq[q],hq,N,w.HIGH)
     F0=evalmap(m,P,Aq,Uq,yq[q],hq,N,q)
     seen={id(I)}
     for v in (G0,C0,S0,F0):
      if id(v)not in seen:merge_margin(MARG,v['margin']);seen.add(id(v))
     if q==53 and idx==m['stateIDs'][0] and W==w.BUDGETS[-1]:
      R1=evalmap(m,P,Aq,Uq,yq[q],hq,N,w.HI2);merge_margin(MARG,R1['margin'])
      if 'endpoint'in S0 and 'endpoint'in R1:
       x=norm(m,exact_diff(S0['endpoint'],R1['endpoint']))
       assert x<1e-60*(1+norm(m,tuple(map(Q,R1['endpoint']))))
       checks.append({'kind':'stored256vs320','method':k,'state':idx,'budget':W,'differenceBound':x})
     V0={'I':I,'G':G0,'C':C0,'S':S0,'F':F0}
     vals={j:r['endpoint']for j,r in V0.items()if 'endpoint'in r};vals['truth']=truth
     err=error_record(m,truth,radius,vals)
     res.append(dict(common,bits=q,storedStep=str(hq),stepElapsedError=str(N*hq-Tspan),
          status={j:compact_status(r)for j,r in V0.items()},**err))
   print(m['id'],idx,k,len(res),'seconds',round(time.monotonic()-now,1),flush=True)
 z={'id':m['id'],'rows':res,'checks':checks,'margin':MARG};OUT.append(z);w.wr(f,{'version':VERSION,'data':z})
 print(m['id'],'complete',len(res),len(checks),MARG,'seconds',round(time.monotonic()-now,1),flush=True)
name='observations.json.gz'if not a.model and not a.method else 'pilot-observations.json.gz'
w.wr(L/name,OUT)
