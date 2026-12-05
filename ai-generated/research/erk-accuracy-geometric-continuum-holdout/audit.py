"""Exact structural support and literal source-table audits (no source PDFs copied)."""
from core import *
from models import *
from primary_tables import *
import importlib.util
def loadmod(path):
 spec=importlib.util.spec_from_file_location('census_support',path);c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c);return c
def structural(source):
 source=Path(source)
 keys=['erk-accuracy-measures-structure-census/census-results.json.gz',
  'erk-accuracy-measures-gap-holdout/census-increment.json.gz',
  'erk-accuracy-analytic-structural-census/analytic-census.json.gz',
  'erk4-independent-signed-residual-holdout/structural-audit.json',
  'erk-accuracy-high-dimensional-holdout/structural-audit.json',
  'erk-accuracy-measures-structure-census/census.py']
 c=loadmod(source/keys[-1]);old={}
 def rd(k):
  p=source/k;return gzread(p)if p.suffix=='.gz'else json.loads(p.read_text())
 roots=rd(keys[0]);gap=rd(keys[1]);ana=rd(keys[2]);p4=rd(keys[3]);hd=rd(keys[4])
 for r in roots['rows']+list(gap['additional'].values())+p4['rows']+hd['rows']:
  if 'signature'in r:old.setdefault(r['signature'],[]).append(r['id'])
 for h,a in ana['examples'].items():old.setdefault(h,[]).extend(a)
 why=['Thin continuous QR with nonnormal linear generator, orthogonalized frame; neither matrix Riccati nor double-bracket diagonalization.',
  'Second-order affine-invariant SPD geodesic rational matrix flow; not matrix square-root or direct linear Lyapunov; exact local invariant makes its flow effectively linear for RK (separate error-geometry caveat).',
  'Path-following log barrier complementarity and varying barrier; distinct from square Newton, generic primal-dual saddle and Fisher-Rao KL.',
  'Smooth height and velocity two-wave conservation system; distinct from scalar Burgers, dispersive KdV or thermal wave-diffusion.',
  'Collisionless gravitational self-consistent phase-space field; distinct from imposed-drift Kramers or local Broadwell scattering.']
 out=[]
 for m,note in zip(models(),why):
  d=m['dimension'];P=Program(m);x=c.variables(d);F=P.evaluator(lambda v:c.sp.Rational(str(v)));f=F(x[:-1]);k,h,degree,rule=c.fp(x,f)
  # Coordinate permutations and signed constant diagonal scaling/time units.
  p=list(reversed(range(d)));r=[c.sp.Rational(((-1)**i)*(i%4+1),i%3+1)for i in range(d)]
  z=F([x[p[i]]/r[p[i]]for i in range(d)]);w=[None]*d
  for i,v in enumerate(z):w[p[i]]=r[p[i]]*v/c.sp.Rational(3,2)
  assert c.fp(x,w)==(k,h,degree,rule)
  out.append({'id':m['id'],'dimension':d,'kind':k,'signature':h,'degree':degree,'rule':rule,'coordinateReplay':True,
     'oldCollisions':sorted(set(old.get(h,[]))),'why':note})
 new={r['signature']for r in out if not r['oldCollisions']}
 return {'priorConservativeCount':hd['newCount'],'newSignatureCount':len(new),'newConservativeTotal':hd['newCount']+len(new),
     'rows':out,'sourceHashes':{k:sha(source/k)for k in keys},
     'scope':'Known source lineages and frozen coordinate/support ledger only; no arbitrary conjugacy or statistically independent scientific population count.'}
def source_audit():
 # Independent univariate series, not rooted-tree arithmetic:
 # f(y)=1+y²/2+y³/6, y(0)=0, exactly truncated through grade six.
 from fractions import Fraction as F
 A,b=huta_penjak();A=tuple(tuple(F(str(a))for a in r)for r in A);b=tuple(F(str(v))for v in b)
 n=6
 def mult(a,b):
  return [sum(a[j]*b[k-j]for j in range(k+1))for k in range(n)]
 def field(a):
  aa=mult(a,a);aaa=mult(aa,a);return [F(k==0)+aa[k]/2+aaa[k]/6 for k in range(n)]
 y=[F(0)]*n
 for j in range(n-1):y[j+1]=field(y)[j]/(j+1)
 true=[F(0)]+[v/(j+1)for j,v in enumerate(field(y))]
 K=[]
 for r in A:
  Y=[F(0)]+[sum(a*K[j][k]for j,a in enumerate(r))for k in range(n-1)]
  K.append(field(Y))
 rk=[F(0)]+[sum(a*K[j][k]for j,a in enumerate(b))for k in range(n)]
 diff=[x-y for x,y in zip(rk,true)]
 assert diff==[F(0)]*n+[F(3689,205286400)]
 T=huta_penjak();c=list(map(sum,T[0]));u=[sum(a*x*x for a,x in zip(r,c))for r in T[0]]
 w=sum(x*a*a*v for x,a,v in zip(T[1],c,u));assert w==Q(2854889,51321600)
 a0,a1=fehlberg67()
 return {'HutaPenjakPrinted':{'doi':'10.21136/AM.1984.104115','sourcePage':'Equation (14), p.421',
    'sourcePDFSHA256':'fa952d0566abf6c17b7b6816bddf2ab139ef07dc6d7ec938a8bb5d782d21856f',
    'failsByGrade':fails(T,8),'bTC2Ac2':str(w),'target':'1/18','relativeResidual':str(18*w-1),
    'scalarIVP':"y'=1+y²/2+y³/6, y(0)=0",'trueSeriesThrough6':list(map(str,true)),'RKSeriesThrough6':list(map(str,rk)),
    'signedDifferenceThrough6':list(map(str,diff)),'scope':'Literal printed coefficients fail even autonomous scalar order6. No claim that authors intended an incorrect formula rather than a printing error.'},
   'FehlbergTableVIII':{'source':'https://ntrs.nasa.gov/api/citations/19680027281/downloads/19680027281.pdf',
      'sourcePage':'NASA TR R-287 p.49','order6FailsByGrade':fails(a0,7),'order7FailsByGrade':fails(a1,8)}}
if __name__=='__main__':
 import argparse
 a=argparse.ArgumentParser();a.add_argument('--source',default=str(REPO));q=a.parse_args()
 s=source_audit();dump(BASE/'source-table-audit.json',s);print('source audit',s,flush=True)
 r=structural(q.source);dump(BASE/'structural-audit.json',r);print('structural audit',r,flush=True)
