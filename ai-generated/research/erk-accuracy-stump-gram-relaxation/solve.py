"""Generate numerical SDP proposals and rigorously verify rounded certificates."""
from core import *
from gram import *
from exact import *
from solvers import *
import argparse,time,os
P=gzread(BASE/'profiles.json.gz')
def write_cert(name,rec):
 f=BASE/('cert-'+name+'.json.gz');tmp=BASE/('tmp-'+name+'-'+str(os.getpid())+'.json.gz');gzwrite(tmp,rec);tmp.replace(f)
def task(name,z,force=False,max_iters=None,eps=None):
 n=z['grade'];e=list(map(Q,z['coefficients']));assert sum(map(abs,e))==1;H=Geometry(n)
 control=[v for v in P['methods']if v['profile']==name and 'expectedNormalizedSquared'in v]
 expected=Q(control[0]['expectedNormalizedSquared'])if control else None
 if not force and (n<=4 or Q(z['scalarLower'])==1):
  rec={'normalizedLowerExactObjective':'1','normalizedUpperExactObjective':'1','normalizedLowerFloat':1.,'normalizedUpperFloat':1.,
       'relativeIntervalWidth':0.,'exactBy':'grade<=4'if n<=4 else 'scalar sign jet'}
  if expected is not None:assert expected==1
  write_cert(name,{'profile':name,'analytic':True,'result':rec})
  print(name,n,'analytic exact=1',flush=True);return
 start=time.monotonic();L,q,eta=normalized(e)
 if n<=6:
  try:X,lam,Y,info=cvx(H,q)
  except Exception as ex:
   print('CVXOPT fallback',n,name,repr(ex),flush=True);X,lam,Y,info=scsrun(H,q,eps=1e-8,max_iters=10000)
 else:X,lam,Y,info=scsrun(H,q,eps=eps if eps is not None else (2e-7 if n<=8 else 8e-7),max_iters=max_iters if max_iters is not None else (20000 if n<=8 else 8000))
 C,R=certify(n,e,X,lam,Y)
 lo,hi=Q(R['normalizedLowerExactObjective']),Q(R['normalizedUpperExactObjective'])
 assert hi>=Q(z['scalarLower'])
 if expected is not None:assert lo**2<=expected<=hi**2
 # Scalar lower attains a true Hilbert field, unlike the SDP primal bound.
 rec={'profile':name,'analytic':False,'solver':info,'certificate':C,'result':R}
 write_cert(name,rec)
 print(name,n,info['solver'],info['status'],'time',round(time.monotonic()-start,2),
       'interval',float(lo),float(hi),'width',R['relativeIntervalWidth'],'scalar',float(Q(z['scalarLower'])),flush=True)
def main():
 p=argparse.ArgumentParser();p.add_argument('--grades',nargs='+',type=int);p.add_argument('--profiles',nargs='+');p.add_argument('--force',action='store_true');p.add_argument('--max-iters',type=int);p.add_argument('--eps',type=float);p.add_argument('--reverse',action='store_true');a=p.parse_args()
 for name,z in sorted(P['profiles'].items(),reverse=a.reverse):
  if a.grades and z['grade']not in a.grades:continue
  if a.profiles and name not in a.profiles:continue
  if (BASE/('cert-'+name+'.json.gz')).exists():continue
  task(name,z,a.force,a.max_iters,a.eps)
if __name__=='__main__':main()
