#!/usr/bin/env python3
"""A posteriori flow-majorant checks, including archived 8H endpoints."""
import argparse,collections,gzip,hashlib,json,sys,math,time
from pathlib import Path
import signed_tail as S
from signed_tail import Q,arb,cv,hi,up,mass,at,nrm2,pair,interval_check,difference

def posterior(F,flow,N,r):
 Y,Z,D=flow;h=F.H*r
 X=mass(Y,r);V=up(cv(h)*mass(D,r,N,integrated=True));a=F.g
 k=cv(h)/(N+2)
 # Exact nonnegative rational coefficients of an outward scalar cubic.
 c0=hi(V);c1=hi(k*(a[1]+2*a[2]*X+3*a[3]*X*X))
 c2=hi(k*(a[2]+3*a[3]*X));c3=hi(k*a[3])
 def P(t):return c0+(c1-1)*t+c2*t*t+c3*t*t*t
 info={'linearCoefficientUpper':float(c1)}
 if not c0:
  result=Q(0)
 elif c1>=1:
  return None,dict(info,status='linear_majorant_ge_one')
 else:
  L=c0/(1-c1)
  if P(L)==0:result=L
  else:
   U=2*L
   if P(U)>0:
    # If twice the linear root fails, try the unique positive minimizer
    # of the convex cubic. The rational test below, not the approximate
    # root formula, is the proof of admissibility.
    if not c3:
     assert c2>0;U=(1-c1)/(2*c2)
    else:
     U=S.ep((cv(2*(1-c1))/(cv(2*c2)+cv(4*c2*c2+12*c3*(1-c1)).sqrt())).mid())
    if U<=L or P(U)>0:
     return None,dict(info,status='positive_supersolution_not_certified')
   assert P(L)>=0 and P(U)<=0
   for j in range(40):
    m=(L+U)/2
    if P(m)<=0:U=m
    else:L=m
   result=U
 assert P(result)<=0
 # Formal coefficient induction uses the exact supersolution above.
 # The outward bound on the difference from the enriched flow is smaller.
 eta=up(k*F.gdiff(X,cv(result)))
 return (cv(result).upper(),eta),dict(info,status='certified',tailUpper=S.outward(result,True),
          enrichedTailUpper=S.outward(hi(eta),True),polynomialSlack=S.outward(-P(result),False))
def actual_displacement(F,rec):
 rad=Q(rec['certificates'][-1]['radiusUpper']if 'certificates'in rec else rec['certificate']['radiusUpper'])
 return tuple(S.abs_interval(Q(v)-y-rad,Q(v)-y+rad)for v,y in zip(rec['endpoint'],F.y))
def run_primary():
 z=[];checks=collections.Counter()
 D=sorted({m['order']+d for m in S.MS.values()for d in S.DEPTHS})
 for m in S.MODELS:
  refs={(r['state'],r['div']):r for r in S.REF[m['id']]['local']}
  for i,y in enumerate(m['states']):
   F=S.Field(m,tuple(map(Q,y)),Q(m['h']))
   for N in D:
    flow=F.flow_data(N)
    for div in (1,2,4):
     u=Q(1,div);old=F.flow_tail(flow,N,u);p,rec=posterior(F,flow,N,u)
     rec.update(id=m['id'],state=i,div=div,N=N,rho=float(F.H*u*F.F/F.L))
     if p:
      E,eta=p;rec.update(tailRatioToPrior=float(hi(E)/hi(old[0])),enrichedRatioToPrior=float(hi(eta)/hi(old[1])))
      actual=nrm2(actual_displacement(F,refs[i,div]))
      bounds=S.bound_with_tail(F,at(flow[1],u),eta)
      checks['primaryDisplacementOverlap']+=1;checks['primaryContainsReference']+=int(interval_check(actual,bounds))
      rec['displacementBounds']=pair(*bounds)
     z.append(rec);checks['primaryTests']+=1;checks['primaryCertified']+=int(p is not None)
 return z,checks
LONG_N=(4,6,8,10,12,16,20,24,32,48,64)
def direct_guard(F,A,b,h):
 K=[];lower=None
 for row in A:
  X=tuple(cv(h)*S.summ(a*v[k]for a,v in zip(row,K)if not a.is_zero())for k in range(F.d))
  for label,c,terms in F.prog.guards:
   g=cv(c)+S.summ(cv(a)*(cv(F.y[i])+X[i])for i,a in terms)
   x=S.lo(g);lower=x if lower is None else min(lower,x)
  K.append(F.eval(X))
 result=tuple(cv(h)*S.summ(a*v[k]for a,v in zip(b,K)if not a.is_zero())for k in range(F.d))
 return result,lower
def run_long():
 out=[];checks=collections.Counter()
 for m in S.MODELS:
  t=S.REF[m['id']]['globalReference'];H=Q(t['horizon']);assert H==8*Q(m['h'])
  F=S.Field(m,tuple(map(Q,m['states'][0])),H,maxn=max(LONG_N))
  actualD=actual_displacement(F,t);dn=nrm2(actualD)
  Z={k:direct_guard(F,*S.TAB[k],H)for k in S.MS};RK={k:v[0]for k,v in Z.items()}
  E={k:nrm2(difference(v[:F.n],actualD))for k,v in RK.items()}
  # All are independent exact intended local methods, a single step
  # over the already archived long endpoint, not a new trajectory.
  assert all(v[0]>0 for v in E.values())
  guard={k:v[1]is None or v[1]>0 for k,v in Z.items()}
  rec={'id':m['id'],'rho':float(H*F.F/F.L),'h':str(H),'trueDisplacement':pair(*dn),'depths':[],
       'stageGuardsCertified':sum(guard.values()),'stageGuardFailures':[k for k,v in guard.items()if not v]}
  checks['longMethods']+=len(S.MS);checks['longMethodGuardsCertified']+=sum(guard.values())
  for N in LONG_N:
   flow=F.flow_data(N);p,info=posterior(F,flow,N,Q(1));info['N']=N
   checks['longFlowTests']+=1
   if p:
    checks['longFlowCertified']+=1;tail,eta=p
    disp=S.bound_with_tail(F,at(flow[1],Q(1)),eta);info['displacementBounds']=pair(*disp)
    checks['longDisplacementOverlap']+=1;checks['longContainsReference']+=int(interval_check(dn,disp))
    V=at(flow[1],Q(1));cells=[]
    for k,meta in S.MS.items():
     bounds=S.bound_with_tail(F,difference(RK[k],V),eta)
     checks['longMethodOverlap']+=1;checks['longMethodContainsReference']+=int(interval_check(E[k],bounds))
     cells.append({'method':k,'order':meta['order'],'actual':pair(*E[k]),'bounds':pair(*bounds),'stageGuardsCertified':guard[k]})
    info['methods']=cells;info['within1p01']=sum(S.ok(x['bounds'],Q(101,100))for x in cells)
   rec['depths'].append(info)
  out.append(rec)
  print('long model',rec['id'],'rho',rec['rho'],'depths',[(v['N'],v['status'],v.get('within1p01'))for v in rec['depths']],flush=True)
 return out,checks

def implicit_regression():
 # Synthetic exact scalar check of the general implicit-stage theorem.
 # Implicit midpoint applied to y'=1+y², at zero, has stage branch
 # X=(1-sqrt(1-h²))/h. No application inventory addition.
 # Use the stage polynomial through order N=3, P(z)=z/2+z³/8.
 h=Q(1,2);N=3;p=arb_poly([0,cv(Q(1,2)),0,cv(Q(1,8))])
 k=arb_poly([1])+p*p
 s=hi(mass((p,),h));T=hi(mass((k,),h,N))
 # Candidate ε=1/48: δ=h ε/2, ε≥T+2Sδ+δ².
 # Prove with exact rational endpoints; no reference is used to tune it.
 eps=Q(1,48);delta=h*eps/2
 assert eps>=T+2*s*delta+delta*delta
 # Full enriched increment z F(P); actual update is 2X.
 point=cv(h)*k(cv(h));exact=2*(1-cv(1-h*h).sqrt())/cv(h)
 bound=h*(2*s*delta+delta*delta)
 assert hi(abs(point-exact))<=bound
 return {'kind':'synthetic implicit midpoint Riccati regression','radius':str(h),'N':N,
         'slopeTailSupersolution':str(eps),'bounds':pair(max(Q(0),S.lo(point)-bound),hi(point)+bound),
         'exactIncrement':pair(S.lo(exact),hi(exact))}
from flint import arb_poly
def main():
 p=argparse.ArgumentParser();p.add_argument('--repo',required=True,type=Path);p.add_argument('--out',type=Path);p.add_argument('--models',nargs='+');a=p.parse_args()
 S.configure(a.repo,False,a.models);st=time.monotonic()
 A,C=run_primary();B,D=run_long();I=implicit_regression();C+=D
 q=[x['tailRatioToPrior']for x in A if x['status']=='certified']
 summary={'checks':dict(C),'primaryTailRatio':S.quant(q),'primaryEnrichedRatio':S.quant(x['enrichedRatioToPrior']for x in A if x['status']=='certified'),
   'long':{x['id']:{'rho':x['rho'],'firstCertifiedN':next((v['N']for v in x['depths']if v['status']=='certified'),None),
           'firstAll1p01N':next((v['N']for v in x['depths']if v.get('within1p01')==len(S.MS)),None),
           'largestCertifiedCount1p01':max(v.get('within1p01',0)for v in x['depths']),'stageGuardsCertified':x['stageGuardsCertified']}for x in B},'implicitRegression':I}
 data={'pins':S.PIN,'summary':summary,'primary':A,'long':B}
 raw=(json.dumps(data,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
 print('summary',json.dumps(summary,sort_keys=True,separators=(',',':')),flush=True)
 print('raw SHA256',hashlib.sha256(raw).hexdigest(),'bytes',len(raw),'compressed',len(gzip.compress(raw,mtime=0)),'seconds',round(time.monotonic()-st,2),flush=True)
 if a.out:
  with gzip.GzipFile(filename=str(a.out),mode='wb',mtime=0)as f:f.write(raw)
if __name__=='__main__':main()
