"""No-fit grade-one endpoint storage calibration via exact time rescaling.

No trajectory solve is repeated. Evaluate f once at each cached rigorous
endpoint centre and use the signed exact first-order consistency defect.
"""
import argparse,math
from pathlib import Path
from collections import Counter
import workload as w
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);a=p.parse_args()
R,T,M,F,H=w.load(a.repo);Q,G=w.Q,w.G
L=w.L;M={m['id']:m for m in M}
S=w.read(L/'scores.json');Bfile=R/'erk-accuracy-consistency-preserving-rounding'/'balanced-weights.json.gz';B=w.read(Bfile)
truth={z['id']:z['references']for z in w.read(L/'references.json.gz')}
obs=w.read(L/'observations.json.gz')
field={}
for m,v in M.items():
 f=w.field(v).evaluator(Q);d={}
 for i in v['stateIDs']:
  y=tuple(map(Q,truth[m][str(i)]['endpoint']));r=tuple(map(Q,f(y)));assert len(r)==len(y)
  d[i]=r
 field[m]=d
def dot(m,x,y):return sum(a*b*z for a,b,z in zip(x,y,M[m]['weights']))/sum(M[m]['weights'])
def norm(m,x):
 with G.context(precision=256):return float(G.sqrt(G.mpfr(dot(m,x,x))))
V=[]
for z in obs:
 mid=z['id']
 for row in z['rows']:
  k=row['method'];q=row['bits'];f=S[k]['formats'][str(q)]
  delta=Q(B[k]['formats'][str(q)]['nearestConsistencyResidual'])
  assert (delta!=0)==(f['leadingGrade']==1)
  if not delta or 'coefficient'not in row['signedErrors']:continue
  a,b=map(Q,f['leadingRelativeBounds']);assert a<=abs(delta)*Q(2)**q<=b
  time=row['steps']*Q(row['storedStep'])
  v=tuple(time*delta*x for x in field[mid][row['state']]);pred=norm(mid,v)
  e=tuple(Q(x)for x in row['signedErrors']['coefficient']);obsn=row['errors']['coefficient']
  if not pred or not obsn:continue
  en=norm(mid,e);assert math.isclose(en,obsn,rel_tol=1e-12,abs_tol=1e-80)
  cos=float(dot(mid,e,v))/(en*pred);assert -1-1e-12<=cos<=1+1e-12
  diff=norm(mid,tuple(a-b for a,b in zip(e,v)))/en
  V.append({'model':mid,'method':k,'state':row['state'],'bits':q,'budget':row['budget'],
   'observedOverTimeRescalingMagnitude':obsn/pred,'directionCosine':max(-1.,min(1.,cos)),
   'relativeVectorDiscrepancy':diff})
def weighted(rows):
 MM={z['model']for z in rows};KK={z['method']for z in rows};D=Counter(M[m]['domain']for m in MM);F=Counter(S[k]['family']for k in KK)
 C=Counter((z['model'],z['method'])for z in rows)
 for z in rows:
  m,k=z['model'],z['method'];yield z,1/len(D)/D[M[m]['domain']]/len(F)/F[S[k]['family']]/C[m,k]
def qtile(rows,key,p):
 a=sorted((z[key],w)for z,w in weighted(rows));t=sum(w for x,w in a);s=0
 for x,w in a:
  s+=w
  if s>=p*t:return x
 return a[-1][0]
Z={'scope':'Grade-one consistency-defect asymptotic, no fit/new trajectories; signed δTq f(y(T)) using cached endpoint centres. Problem-conditioned calibration, not a new intrinsic score.',
 'rows':len(V),'sourceHash':w.digest(Bfile),'panels':{}}
for q in w.FORMATS:
 for W in w.BUDGETS:
  r=[z for z in V if z['bits']==q and z['budget']==W]
  for label,F0 in [('all',r),('external',[z for z in r if S[z['method']]['group']!='internal-exact'])]:
   Z['panels'][f'{q}/{W}/{label}']={'rows':len(F0),**{k:[qtile(F0,k,p)for p in (.1,.5,.9)]for k in
     ('observedOverTimeRescalingMagnitude','directionCosine','relativeVectorDiscrepancy')}}
w.dump(L/'rescale-summary.json',Z)
for k,z in Z['panels'].items():print(k,z)
