"""Extend previously verified endpoint references to the frozen longer horizons."""
import argparse,sys,time,json,hashlib,math
from pathlib import Path
import design as d
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--prior-cache',type=Path);p.add_argument('--design-only',action='store_true')
a=p.parse_args();R=a.repo.resolve();E=R/'erk-accuracy-embedded-adaptive'
M,S,D,H=d.inputs(R);d.dump(d.L/'design.json',D);d.dump(d.L/'input-hashes.json',H)
print('FROZEN',len(S),'methods',len(M),'models',sum(map(len,d.TOLS.values())),'format/tol choices',d.digest(d.L/'design.json'),flush=True)
if a.design_only:raise SystemExit(0)
sys.path.insert(0,str(E))
from reference import Program,Poly,series,certify,reference
from gmpy2 import mpq as Q
import gmpy2 as G
from flint import arb,arb_mat,fmpq,ctx
def cv(x):
 a=Q(x);return arb(fmpq(int(a.numerator),int(a.denominator)))
def endpoints(v):
 a,b=(Q(str(x.fmpq()))for x in (v.lower(),v.upper()));return (a+b)/2,(b-a)/2
def up(r):
 with G.context(precision=128,round=G.RoundUp):return str(Q(G.mpfr(r)))
def canonical(z):return hashlib.sha256(json.dumps(z,sort_keys=True,separators=(',',':'),allow_nan=False).encode()).hexdigest()
def analytic(mid,y,T,bits=448):
 ctx.prec=bits;T=cv(T)
 if mid=='noncommuting-linear-time':
  x,z,t=map(cv,y);v=z*(2*T).exp()
  out=((x-t*z)*(-T).exp()+(t+T)*v,v,t+T)
 else:
  # Mean and packed covariance moment system, augmented by constant one.
  assert mid=='ou-second-moment'
  A=[[0,1,0,0,0,0],[-1,Q(-1,2),0,0,0,0],[0,0,0,2,0,0],
     [0,0,-1,Q(-1,2),1,0],[0,0,0,-2,-1,1],[0,0,0,0,0,0]]
  B=arb_mat([[T*cv(x)for x in r]for r in A]).exp()
  X=B*arb_mat([[cv(x)]for x in (*y,Q(1))]);out=tuple(X[i,0]for i in range(5))
 z=[endpoints(x)for x in out];return tuple(x for x,r in z),max(r for x,r in z)
def extend(P,y,T,n,segments,bits,initial_radius):
 y=tuple(map(Q,y));h=Q(T)/segments;r=Q(initial_radius);maxrad=r;exps=[]
 for j in range(segments):
  X=series(P,y,h,n,bits);end,rad,eps,ex=certify(P,y,h,X)
  r=rad+r*2**ex
  if r>=Q(1,64):raise ArithmeticError('propagated radius escaped tube')
  maxrad=max(maxrad,r);y=tuple(end);exps.append(ex)
 return y,r,exps,maxrad
def alternate(P,y,T,n,segments,bits):
 h=Q(T)/segments;y=tuple(map(Q,y))
 for _ in range(segments):
  X=series(P,y,h,n,bits)
  with G.context(precision=bits):y=tuple(Q(sum(row,G.mpfr(0)))for row in X)
 return y
def prefix(m,P):
 name=f'reference-{m["index"]:02d}.json.gz';p=a.prior_cache/name if a.prior_cache else None
 if p and p.exists():
  assert d.digest(p)==m['oldReferenceSHA256'],('changed archived prefix',m['id'])
  v=d.read(p)['adaptiveEndpoint'];origin='verified cached prior endpoint'
 else:
  # The public preceding packet pins the complete old reference file;
  # reconstruct just its adaptive endpoint using its exact reference code.
  v=reference(P,tuple(map(Q,m['initialState'])),Q(m['oldHorizon']),8)
  origin='reconstructed prior endpoint by pinned reference code'
 return v,origin
out=[]
for m in M:
 now=time.monotonic();P=Poly(Program(m));y=tuple(map(Q,m['initialState']));T0=Q(m['oldHorizon']);T=Q(m['horizon'])
 old,origin=prefix(m,P);c0=tuple(map(Q,old['endpoint']));r0=Q(old['certifiedRadiusUpper'])
 z={'id':m['id'],'horizon':str(T),'priorHorizon':str(T0),'priorFullReferenceSHA256':m['oldReferenceSHA256'],
    'priorEndpointSHA256':canonical(old),'priorRadiusUpper':str(r0)}
 if m['id'] in ('ou-second-moment','noncommuting-linear-time'):
  c,r=analytic(m['id'],y,T);c1,r1=analytic(m['id'],y,T0);assert max(abs(a-b)for a,b in zip(c1,c0))<=r1+r0
  c2,r2=analytic(m['id'],y,T,512);assert max(abs(a-b)for a,b in zip(c,c2))<=r+r2
  z.update(kind='independent rigorous analytic Arb, prefix overlap and 512-bit enclosure crosscheck',endpoint=list(map(str,c)),radiusUpper=up(r),
    radiusFloat=float(r),prefixOverlapDifference=float(max(abs(a-b)for a,b in zip(c1,c0))),
    alternateDifference=float(max(abs(a-b)for a,b in zip(c,c2))))
 else:
  # First attempt continuation of the already rigorous endpoint. If the
  # prior radius is too large after propagation, restart reference from
  # the original exact state at more precision. Both rules predeclared.
  seg0=max(12,3*old['segments']);answer=None;attempts=[]
  for useprefix,segments,n,bits in [(True,seg0,80,448),(True,max(32,seg0*2),96,512),
      (False,32,96,640),(False,64,96,640),(False,128,112,704)]:
   try:
    C,rad,ex,Mx=extend(P,c0 if useprefix else y,T-T0 if useprefix else T,n,segments,bits,r0 if useprefix else Q(0))
    attempts.append(dict(prefix=useprefix,segments=segments,degree=n,bits=bits,radius=float(rad)))
    if rad<Q(1,10**54):answer=(C,rad,ex,Mx,useprefix,segments,n,bits);break
   except (AssertionError,ArithmeticError,ValueError,OverflowError)as e:
    attempts.append(dict(prefix=useprefix,segments=segments,degree=n,bits=bits,failure=type(e).__name__))
  if answer is None:
   z.update(status='reference-unresolved',attempts=attempts);out.append(z);print(m['id'],z,flush=True);continue
  C,rad,ex,Mx,useprefix,segments,n,bits=answer
  # Independent higher degree/precision continuation with a different
  # mesh from the original exact start; the primary endpoint is already
  # rigorous, alternate is a further numerical check.
  n2=n+16;s2=max(32,2*(segments+(old['segments']if useprefix else 0)));bits2=max(512,bits+64)
  V=alternate(P,y,T,n2,s2,bits2);err=max(abs(a-b)for a,b in zip(C,V))
  assert err<=max(rad*2,Q(1,10**58)),(m['id'],float(err),float(rad))
  z.update(kind='exact polynomial Taylor residual tubes',extendedPriorCenter=useprefix,endpoint=list(map(str,C)),radiusUpper=up(rad),
    radiusFloat=float(rad),degree=n,bits=bits,segments=segments,maximumTubeRadius=float(Mx),growthExponents=ex,
    alternateDegree=n2,alternateSegments=s2,alternateBits=bits2,alternateDifference=float(err),attempts=attempts)
 z['status']='complete';assert Q(z['radiusUpper'])<Q(1,10**54);out.append(z)
 print(m['id'],origin,'radius',z['radiusFloat'],'kind',z['kind'],'secs',round(time.monotonic()-now,2),flush=True)
 d.wr(d.L/'references.json.gz',out)
d.wr(d.L/'references.json.gz',out)
print('references complete',sum(z['status']=='complete'for z in out),'of',len(M),flush=True)
