"""Exploratory no-fit adaptive principal global-error propagation.

No new original ODE trajectory or RK tableau solve. Uses the already
frozen certified path and signed local coefficient nodes. Approximate
the normalized variational inhomogeneous equation on 16/32 intervals.
This is a secondary analysis on the same observed holdout, not a new
independent prospective experiment.
"""
import argparse,math,statistics,collections
from pathlib import Path
from gmpy2 import mpq as Q
import design as d
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--models',type=Path,required=True);a=p.parse_args()
M,S,D,H=d.inputs(a.repo,a.models);M={m['id']:m for m in M}
assert d.read(d.L/'design.json')==D and d.read(d.L/'input-hashes.json')==H
for v in (d.L/'PREDICTION-FREEZE.sha256').read_text().splitlines():
 sha,name=v.split();assert sha==d.digest(d.L/name)
PATH={z['id']:z['nodes']for z in d.read(d.L/'flow-paths.json.gz')};P={z['id']:z['methods']for z in d.read(d.L/'predictions.json.gz')}
O={z['id']:z['rows']for z in d.read(d.L/'observations.json.gz')}
def jac(m,node):
 # Independently differentiate exact rational polynomial monomials at
 # the certified path's center, then convert for numerical propagation.
 n=m['dimension'];x=tuple(map(Q,node['state']))+(Q(node['time']),);z=[]
 for row in m['monomials']:
  rr=[Q(0)]*n
  for c,mon in row:
   for k,j in enumerate(mon):
    if j<n:rr[j]+=Q(c)*math.prod(x[i]for i in mon[:k]+mon[k+1:])
  z.append(tuple(map(float,rr)))
 return tuple(z)
def rms(v):return math.sqrt(sum(z*z for z in v)/len(v))
def propagate(J,F,H,stride):
 # Each macro uses J,F at start, midpoint and end. No new evaluations
 # of a tableau on the original field; only a linear variational solve.
 n=len(F)-1;assert n% (2*stride)==0
 h=2*stride*H/n;y=[0.]*len(F[0])
 def rhs(i,x):return [a+sum(v*w for v,w in zip(r,x))for r,a in zip(J[i],F[i])]
 for a in range(0,n,2*stride):
  b=a+stride;c=a+2*stride
  k1=rhs(a,y);k2=rhs(b,[x+h/2*v for x,v in zip(y,k1)])
  k3=rhs(b,[x+h/2*v for x,v in zip(y,k2)]);k4=rhs(c,[x+h*v for x,v in zip(y,k3)])
  y=[x+h*(u+2*v+2*w+z)/6 for x,u,v,w,z in zip(y,k1,k2,k3,k4)]
 return y
def quant(v):
 z=sorted(v);n=len(z)
 if not n:return dict(n=0,min=None,p10=None,median=None,p90=None,max=None)
 def f(a):
  x=(n-1)*a;i=int(x);return z[i]+(x-i)*(z[min(n-1,i+1)]-z[i])
 return dict(n=n,min=z[0],p10=f(.1),median=f(.5),p90=f(.9),max=z[-1])
out=[];rows=[]
for mid,m in M.items():
 H=float(Q(m['horizon']));J=[jac(m,z)for z in PATH[mid]]
 tab={}
 for k,z in P[mid].items():
  p=z['order'];D=[a['physicalRMS']for a in z['nodes']]
  assert all(a>0 for a in D)
  F=[[(.9**p)*(D0/2**p)**(1/(p+1))*x/D0 for x in a['signedLocalCoefficient']]for a,D0 in zip(z['nodes'],D)]
  fine=propagate(J,F,H,1);coarse=propagate(J,F,H,2);r=rms(fine)
  tab[k]={'normalizedErrorPrediction':fine,'normalizedErrorRMS':r,'refinementAbsoluteRMS':rms([a-b for a,b in zip(fine,coarse)]),
          'refinementRelativeRMS':rms([a-b for a,b in zip(fine,coarse)])/r if r else None}
  for a in O[mid]:
   if a['method']!=k or a['status']!='complete' or not r:continue
   e=a['normalizedToleranceExponent'];obs=[v*2**(e*p)for v in a['signedEndpointError']]
   q=rms(obs)
   if not q:continue
   cos=sum(x*y for x,y in zip(obs,fine))/len(obs)/q/r
   rows.append(dict(id=mid,method=k,family=S[k]['family'],group=S[k]['group'],order=p,normalizedToleranceExponent=e,
                    predictedMagnitude=r,observedMagnitude=q,observedOverPred=q/r,
                    directionCosine=cos,relativeVectorError=rms([x-y for x,y in zip(obs,fine)])/q,
                    refinementRelativeRMS=tab[k]['refinementRelativeRMS']))
 out.append({'id':mid,'methods':tab})
summary={}
for e in d.K:
 for ext in (False,True):
  z=[x for x in rows if x['normalizedToleranceExponent']==e and (not ext or x['group']in ('published-radical','exact-nearby'))]
  summary[f'{e}-'+('external'if ext else'all')]={'count':len(z),'ratio':quant([x['observedOverPred']for x in z]),
        'cosine':quant([x['directionCosine']for x in z]),'relativeVectorError':quant([x['relativeVectorError']for x in z]),
        'maxRefinementRelativeRMS':max(x['refinementRelativeRMS']for x in z)}
d.wr(d.L/'global-prediction.json.gz',{'predictions':out,'comparisons':rows,'summary':summary})
print(summary)
