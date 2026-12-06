"""Replay new native anchored outputs, reusing old direct statistics."""
import argparse,sys,gzip,json,hashlib,math,time
from pathlib import Path
from collections import defaultdict
import numpy as np
L=Path(__file__).resolve().parent
P=argparse.ArgumentParser();P.add_argument('--source',type=Path,required=True);P.add_argument('format',type=int,choices=(32,64))
P.add_argument('--global-mode',action='store_true');P.add_argument('--model',type=int);a=P.parse_args()
ROOT=a.source.resolve();sys.path.insert(0,str(ROOT))
from common import *
FMT=a.format;q=FORMATS[FMT][0];GLOBAL=a.global_mode
FLOOR=2.**-130
NAME={v['index']:k for k,v in METHODS.items()}
def read(p):return json.load(gzip.open(p,'rt'))
def wr(p,x):
 with gzip.GzipFile(p,'wb',mtime=0)as f:f.write(json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
I=json.load(open(L/'input-hashes.json'))
for k,h in I.items():assert sha(ROOT/k)==h
def norm(v):return G.sqrt(sum(x*x for x in v))
def diff(a,b):return tuple(x-y for x,y in zip(a,b))
def rms(E):
 x=np.asarray(E,float)
 return np.sqrt(np.mean(np.linalg.norm(x,axis=-1)**2,axis=0))
def vrms(E):return np.sqrt(np.mean(np.asarray(E,float)**2,axis=0))
def nonzero(v):return tuple(v)
def coeff_effective(T):
 A,b,c=T;d=dict(b);r=sum(d.values(),Q(0))-1
 d[0]=d.get(0,Q(0))-r
 out=(A,tuple(sorted((i,v)for i,v in d.items()if v)),c)
 assert sum(v for i,v in out[1])==1
 return out,r
def bitsline(f):
 r=f.readline().decode().split();assert len(r)>=4
 i,j,k=map(int,r[:3]);return i,j,k,tuple(int(x,16)for x in r[3:])
def vector(v,den,floor=True):
 z=np.asarray([float(x/den)for x in v],float)
 return np.where(abs(z)<FLOOR,0.,z)if floor else z
def mxrel(A,B):
 return max(float(norm(diff(x,y))/norm(y))if norm(y)else float(norm(diff(x,y)))for x,y in zip(A,B))
def exactflow(t,y,h,bits=320):
 with G.context(precision=bits):
  t=G.mpfr(t);x,z=map(G.mpfr,y);h=G.mpfr(h);w=z*G.exp(2*h)
  return ((x-t*z)*G.exp(-h)+(t+h)*w,w)
def anchor_step(T,P,t,y,h,pol,both=False):
 # The original stage arithmetic graph is unchanged.
 A,b,c=T;d=len(y);z=type(h)(0);k=[]
 def ma(a,v,w):return G.fma(a,v,w)if pol&1 else a*v+w
 def update(a,v,w):return G.fma(a,v,w)if pol&2 else a*v+w
 for i,row in enumerate(A):
  r=normal_sum(row,k,d,z,ma)
  v=tuple(update(h,x,yy)for x,yy in zip(r,y))if row else tuple(y)
  ti=update(h,c[i],t)if P.has_time and c[i]!=0 else t
  k.append(P.calc(ti,v))
 w=[z]*d
 for i,b0 in b:
  if i==0:continue
  for j in range(d):w[j]=ma(b0,k[i][j]-k[0][j],w[j])
 w=tuple(x+a for x,a in zip(k[0],w))
 def end(w):
  inc=tuple(h*v for v in w)
  y1=tuple(update(h,v,x)for v,x in zip(w,y))if pol&2 else tuple(x+v for x,v in zip(y,inc))
  return inc,y1
 centered=end(w)
 if not both:return centered
 # Only the original output combination, at the very same computed slopes.
 # This is not another native baseline or another traversal of the stages.
 direct=end(normal_sum(b,k,d,z,ma))
 return centered,direct,k
def refs_local(T0,T1,r,P,t,y,h,prec):
 with G.context(precision=prec):
  t=G.mpfr(t);y=tuple(map(G.mpfr,y));h=G.mpfr(h)
  x0=step(casttab(T0,G.mpfr),P,t,y,h);d,e,Z=step(casttab(T1,G.mpfr),P,t,y,h,trace=True)
  de=tuple(a-h*G.mpfr(r)*k for a,k in zip(d,Z[0][2]))
  x2=(de,tuple(v+w for v,w in zip(y,de)))
  return x0,(d,e),x2
def refs_global(T,P,t,y,h,grid,prec):
 with G.context(precision=prec):
  V=casttab(T,G.mpfr);y=tuple(map(G.mpfr,y));h=G.mpfr(h)
  for tt in grid:d,y=step(V,P,G.mpfr(tt),y,h)
  return d,y
def normalized(nat,R0,R1,den):
 C=[vector(diff(x,y),n)for x,y,n in zip(R1,R0,den)]
 A=[vector(diff(x,y),n)for x,y,n in zip(nat,R1,den)]
 return C,[A[0],A[1],A[0]+C[0],A[1]+C[1]]
def formed(K,T1,T2,h,act0,act2,den):
 # Exact rational ideal output at the replayed actual binary slopes.
 K=tuple(tuple(map(Q,v))for v in K);h=Q(h)
 D=[]
 for T,nat in ((T1,act0),(T2,act2)):
  b=T[1];ideal=tuple(h*sum(a*K[i][j]for i,a in b)for j in range(len(K[0])))
  e=vector(tuple(Q(v)-x for v,x in zip(nat,ideal)),den,False)
  correct=sum(samebits(bits_native(v,FMT),bits_exact(x,FMT),FMT)for v,x in zip(nat,ideal))
  D.append((float(np.linalg.norm(e)),correct,len(ideal)))
 return D
def compare(x,y):
 x,y=float(x),float(y)
 return abs(x-y)<=3e-11*max(abs(x),abs(y),1e-70)
def audit_array(x,y,report):
 X=np.asarray(x,float);Y=np.asarray(y,float);assert X.shape==Y.shape
 for u,v in zip(X.flat,Y.flat):
  assert compare(u,v),(u,v)
  report['archivedRMSChecks']+=1
  d=abs(u-v)/max(abs(u),abs(v),1e-70);report['maxArchiveRelativeDifference']=max(report['maxArchiveRelativeDifference'],d)
def exact_native_replay(T1,T2,P,t,y,h,raw,report,grid=None):
 out=[];base=[];slopes=[]
 with G.context(G.ieee(FMT)) as ctx:
  V=casttab(T1,G.mpfr);tt=G.mpfr(t);hh=G.mpfr(h);yy=tuple(map(G.mpfr,y))
  for pol,expected in enumerate(raw):
   if grid is None:
    A,B,K=anchor_step(V,P,tt,yy,hh,pol,both=True);base.append(B);slopes.append(K)
   else:
    rr=yy
    for ti in grid:dd,rr=anchor_step(V,P,G.mpfr(ti),rr,hh,pol)
    A=(dd,rr)
   got=tuple(bits_native(v,FMT)for row in A for v in row)
   assert len(got)==len(expected)
   assert all(samebits(x,y,FMT)for x,y in zip(got,expected)),(FMT,pol,got,expected)
   report['nativeCoordinatesReplayed']+=len(got);report['signedZeroDifferences']+=sum(x!=y for x,y in zip(got,expected))
   out.append(A)
  assert not(ctx.overflow or ctx.underflow or ctx.divzero or ctx.invalid),(FMT,ctx)
 return out,base,slopes
def old_local():
 z=read(ROOT/f'compact{FMT}-cells.json.gz');return {(v['model'],v['method'],v['step']):v for v in z['cells']}
def old_global():
 z=read(ROOT/f'global{FMT}-cells.json.gz');return {(v['model'],v['method'],v['step'],v['state']):v for v in z['cells']}
def local_cell(rows,key,old,report):
 # All 32 states, same archived normalizer in both forms.
 b=old[key];E0=np.asarray([v['direct']for v in rows],float);E2=np.asarray([v['anchor']for v in rows],float)
 r0=rms(E0);r2=rms(E2)
 audit_array(r0,[[x['rms']for x in p['channels']]for p in b['policies']],report)
 C0=rms([v['coeff0']for v in rows]);C2=rms([v['coeff2']for v in rows])
 audit_array(C0,[x['rms']for x in b['coefficient']],report)
 H=[]
 for l,h in ((0,16),(16,32)):
  audit_array(rms(E0[l:h]),[[x['rms']for x in p['halves'][l//16]['channels']]for p in b['policies']],report)
  H.append(rms(E2[l:h]).tolist())
 F=np.asarray([v['formation']for v in rows],float) # state, policy, form, (norm,correct,components)
 out={'model':key[0],'method':key[1],'step':key[2],'N':len(rows),'coefficient':C2.tolist(),
      'channels':r2.tolist(),'halves':H,
      'conditionalFormationRMS':vrms(F[:,:,:,0]).tolist(),
      'correctComponentFraction':np.mean(F[:,:,:,1]/F[:,:,:,2],axis=0).tolist(),
      'correctFullIncrementFraction':np.mean(F[:,:,:,1]==F[:,:,:,2],axis=0).tolist()}
 if 'trueAnchor'in rows[0]:
  out['trueFlowRMS']=rms([v['trueAnchor']for v in rows]).tolist()
  ans=analytic['local'+str(FMT)][(key[1],key[2])]
  audit_array(rms([v['trueDirect']for v in rows]),ans,report)
 return out
analytic0=read(ROOT/'analytic-cells.json.gz')
analytic={k:{(z['method'],z['steps']if 'steps'in z else z['step']):z['RMS']for z in v['cells']}for k,v in analytic0.items()}
OLD=old_global()if GLOBAL else old_local()
native=L/(('global'if GLOBAL else 'local')+str(FMT)+'.native.gz')
CACHE=L/'cache';CACHE.mkdir(exist_ok=True)
VERSION=hashlib.sha256(Path(__file__).read_bytes()+native.read_bytes()+json.dumps(I,sort_keys=True).encode()).hexdigest()
def report0():return {'records':0,'nativeCoordinatesReplayed':0,'signedZeroDifferences':0,'archivedRMSChecks':0,
 'maxArchiveRelativeDifference':0.,'maxHighPrecisionReferenceRelativeDifference':0.,
 'highPrecisionRechecks':0,'dyadicEqualityChecks':0,'conditionalComponentChecks':0}
def merge(report1,report2):
 for k,v in report2.items():report1[k]=max(report1[k],v)if k.startswith('max')else report1[k]+v
ALL=[];total=report0();lastmodel=None;localrows=[];lastkey=None;Mout=[];report=report0();skip=False;cached=None;t0=time.monotonic()
def complete():
 global localrows,lastkey,Mout,report
 if lastmodel is None:return
 if skip:
  ALL.extend(cached['data']);merge(total,cached['report'])
  print(FMT,GLOBAL,lastmodel,'resumed',flush=True);return
 if localrows:
  assert len(localrows)==32;Mout.append(local_cell(localrows,lastkey,OLD,report))
  localrows=[];lastkey=None
 f=CACHE/(('global'if GLOBAL else 'local')+str(FMT)+'-'+str(lastmodel)+'.json.gz')
 wr(f,{'version':VERSION,'data':Mout,'report':report});ALL.extend(Mout);merge(total,report)
 print(FMT,GLOBAL,lastmodel,report,'seconds',round(time.monotonic()-t0,1),flush=True)
 Mout=[];report=report0()

with gzip.open(native,'rb')as f,G.context(precision=384):
 for idx,(m,v,s,st,N,h)in enumerate(cases(FMT,GLOBAL)):
  raw=[]
  for pol in range(4,8):
   i,p,ff,row=bitsline(f);assert (i,p,ff)==(idx,pol,0);raw.append(row)
  mid=m['index']
  if a.model is not None and mid!=a.model:continue
  if mid!=lastmodel:
   complete();lastmodel=mid
   z=CACHE/(('global'if GLOBAL else 'local')+str(FMT)+'-'+str(mid)+'.json.gz')
   cached=read(z)if z.exists()else None
   skip=bool(cached and cached.get('version')==VERSION)
  if skip:continue
  name=NAME[v['index']];key=(m['id'],name,s);P0=PROGS[mid]
  t,y=inputs(st,FMT);T0=table(v);T1=table(v,FMT);T2,r=coeff_effective(T1)
  u=G.exp2(-q);grid=[format_bits_q(t+i*h,FMT)if P0.has_time else t for i in range(N)]if GLOBAL else None
  if ispow2(h):
   assert raw[0]==raw[2]and raw[1]==raw[3];report['dyadicEqualityChecks']+=2
  actual,base,slopes=exact_native_replay(T1,T2,P0,t,y,h,raw,report,grid)
  report['records']+=4
  if not GLOBAL:
   R0,R1,R2=refs_local(T0,T1,r,P0,t,y,h,320)
   if st['id']in (0,16):
    S0,S1,S2=refs_local(T0,T1,r,P0,t,y,h,192)
    x=max(mxrel(a,b)for a,b in ((S0,R0),(S1,R1),(S2,R2)))
    # Also independently reconstruct the high-precision anchored map
    # by direct evaluation of its exact effective weights.
    Rtest=refs_global(T2,P0,t,y,h,[t],320);x=max(x,mxrel(Rtest,R2))
    assert x<2.**-140;report['highPrecisionRechecks']+=1
    report['maxHighPrecisionReferenceRelativeDifference']=max(report['maxHighPrecisionReferenceRelativeDifference'],x)
   den=[u*norm(v)for v in R1];assert all(x>0 for x in den)
   i0=[normalized(A,R0,R1,den)for A in base];i2=[normalized(A,R0,R2,den)for A in actual]
   forms=[formed(K,T1,T2,h,B[0],A[0],den[0])for K,B,A in zip(slopes,base,actual)]
   report['conditionalComponentChecks']+=sum(v[2]for r0 in forms for v in r0)
   row={'direct':[A for C,A in i0],'anchor':[A for C,A in i2],'coeff0':i0[0][0],'coeff2':i2[0][0],'formation':forms}
   if m['id']=='noncommuting-linear-time':
    X=exactflow(t,y,h);E=(diff(X,tuple(map(G.mpfr,y))),X);denT=[u*norm(v0)for v0 in E]
    def truth(nat,R):
     return [[vector(diff(R0[j],E[j]),denT[j],False),vector(diff(R[j],R0[j]),denT[j],False),vector(diff(nat[j],R[j]),denT[j],False),
                  vector(diff(nat[j],E[j]),denT[j],False)]for j in range(2)]
    row['trueDirect']=[truth(A,R1)for A in base];row['trueAnchor']=[truth(A,R2)for A in actual]
   if lastkey is not None and key!=lastkey:
    assert len(localrows)==32;Mout.append(local_cell(localrows,lastkey,OLD,report));localrows=[]
   lastkey=key;localrows.append(row)
  else:
   old=OLD[(*key,st['id'])];assert old['N']==N
   R0=refs_global(T0,P0,t,y,h,grid,320);R2=refs_global(T2,P0,t,y,h,grid,320)
   S0=refs_global(T0,P0,t,y,h,grid,192);S2=refs_global(T2,P0,t,y,h,grid,192);x=max(mxrel(S0,R0),mxrel(S2,R2))
   assert x<2.**-140;report['highPrecisionRechecks']+=1;report['maxHighPrecisionReferenceRelativeDifference']=max(report['maxHighPrecisionReferenceRelativeDifference'],x)
   # Use the archived original-stored-map norm (binary64 diagnostic)
   # so the anchored and direct metrics have the same scale.
   den=[u*G.mpfr(x)for x in old['referenceNorms']]
   rr=[normalized(A,R0,R2,den)for A in actual]
   row={'model':m['id'],'method':name,'step':s,'state':st['id'],'N':N,
    'coefficient':np.linalg.norm(np.asarray(rr[0][0],float),axis=-1).tolist(),
    'channels':np.linalg.norm(np.asarray([r[1]for r in rr],float),axis=-1).tolist()}
   if m['id']=='noncommuting-linear-time':
    X=exactflow(t,y,N*h);grid0=[t+i*h for i in range(N)]
    Y=R0[1]if grid0==grid else refs_global(T0,P0,t,y,h,grid0,320)[1]
    denT=u*norm(X);c0=[norm(diff(a,b))/denT for a,b in ((Y,X),(R0[1],Y),(R2[1],R0[1]))]
    row['trueFlow']=[[float(a)for a in c0+[norm(diff(A[1],R2[1]))/denT,norm(diff(A[1],X))/denT]]for A in actual]
   Mout.append(row)
 assert not f.read(1)
 complete()
if not GLOBAL:
 assert len(ALL)==(len(METHODS)*4*(1 if a.model is not None else len(MODELS)))
label=('global'if GLOBAL else 'local')+str(FMT)
if a.model is not None:label+=f'-model{a.model}'
wr(L/(label+'-anchor-cells.json.gz'),{'report':total,'cells':ALL})
print(label,total,'cells',len(ALL),'seconds',round(time.monotonic()-t0,1),flush=True)
