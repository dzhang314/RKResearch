"""Extract only the ten published p5 method scores needed for the equal-support sanity check."""
import argparse,gzip,json,statistics
from pathlib import Path
from fractions import Fraction as Fr
p=argparse.ArgumentParser()
for k in ('truth_tableaux','trajectory','atlas','earth','spatial','gaps_cache','dysts','detest','output'):p.add_argument('--'+k,required=True,type=Path)
a=p.parse_args()
def read(p):
 b=p.read_bytes();return json.loads(gzip.decompress(b) if b[:2]==b'\x1f\x8b' else b)
K=read(a.truth_tableaux);M=sorted(n for n,r in K.items() if r['group']=='published' and r['order']==5)
R={}
def put(study,n,m,z):
 if m not in M or z is None:return
 R.setdefault((study,n),{})[m]=float(z)
agg=[('trajectory',a.trajectory),('atlas',a.atlas),('Earth',a.earth),('spatial/atmospheric holdout',a.spatial)]
for study,src in agg:
 for r in read(src)['data']:
  if study=='trajectory':
   m,n,q,count,err=r[:5]
  else:n,m,q,count,err=r[:5]
  if q==53:put(study,n,m,err)
for f in a.gaps_cache.glob('*.json.gz'):
 rs=read(f)[0];n=rs[0][0]
 for m in M:put('structural gap holdout',n,m,statistics.median(v[5] for v in rs if v[1]==m and v[4]==53))
for r in read(a.dysts)['cases']:
 if r['status']=='run':
  for m,es in r['estimates'].items():put('dysts',r['name'],m,es[-1])
for n,rr in read(a.detest)['rows'].items():
 for m,obs in rr.items():put('DETEST',n,m,float(Fr(obs['principalSq']))**.5)
out={'methods':M,'protocol':'Local truncation comparison; atlas/Earth/spatial/gaps median finite four points; trajectories aggregate first-step; dysts smaller mesh principal step-doubling; DETEST exact principal coefficient norm. Compare method orderings, not absolute errors between protocols.','rows':[[s,n,*[w.get(m) for m in M]] for (s,n),w in sorted(R.items())]}
with gzip.GzipFile(a.output,'wb',mtime=0) as g:g.write(json.dumps(out,separators=(',',':')).encode())
print(len(out['rows']),sum(all(v is not None for v in r[2:]) for r in out['rows']))
