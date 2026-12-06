"""Exact lower-order leakage after the selected consistency-preserving rounding."""
import argparse,json,gzip,sys,hashlib,math,time
from pathlib import Path
P=argparse.ArgumentParser();P.add_argument('--repo',type=Path,required=True);P.add_argument('--tree-source',type=Path);a=P.parse_args()
R=a.repo;S=a.tree_source or R/'erk-accuracy-tree-conditioning-empirical';W=R/'erk-accuracy-canonical-conditioning-empirical'
for z in (S,W,R/'erk-accuracy-external-exact-high-orders',R/'erk-accuracy-scalar-minimax-profile'):sys.path.insert(0,str(z))
from tree_ad import *
from catalog import catalog,load_file
from conditioning import Domain
def read(p):return json.load(gzip.open(p,'rt'))
T,H=catalog(R);B=read('balanced-weights.json.gz');OLD=read(S/'cq-scores.json.gz');ctx.prec=448;OUT={}
for k,z in B.items():
 if z.get('literalAliasOf'):continue
 D=Domain(T[k]);A=T[k]['table'];p=z['order'];R0={}
 for q in (11,24,53):
  f=z['formats'][str(q)];v=f['extended']
  if not v['feasible']or Q(f['nearestConsistencyResidual'])==0:continue
  x,y,unknown=actual_round(D,A,q);b0=tuple(map(Q,f['nearest']));b1=tuple(map(Q,v['balanced']))
  assert sum(b0)!=1 and sum(b1)==1
  assert all(same(a,b)for a,b in zip(y,b0))
  if isinstance(y[0],arb):b1=tuple(ball(a)for a in b1)
  F=Forward((x,b1),p);u=Q(2)**(-q);rows=[]
  for n in range(1,p+1):
   L=Max();C=Max()
   for t in map(canon,trees(n)):
    w=F.weight(t);r=abs(sub(fac(t)*w,Q(1)))/(ball(u)if isinstance(w,arb)else u)
    L.add(r,t);C.add(r/(fac(t)*sym(t)),t)
   rows.append({'relativeMax':L.store(),'conventionalMax':C.store()})
  F.clear();assert Q(rows[0]['relativeMax'][1])==0
  pos=[i+1 for i,r in enumerate(rows)if Q(r['relativeMax'][1])>0];defn=[i+1 for i,r in enumerate(rows)if Q(r['relativeMax'][0])>0]
  new=[str(max(Q(r['relativeMax'][j])for r in rows))for j in (0,1)]
  old=OLD[k]['rounding'][str(q)]['maxRelativeLeakageThroughP']
  R0[str(q)]={'grades':rows,'firstPossibleGrade':pos[0]if pos else None,'firstDefiniteGrade':defn[0]if defn else None,
              'newMaxRelativeThroughP':new,'oldMaxRelativeThroughP':old,'unresolvedAEntries':unknown}
 if R0:OUT[k]=R0
 Domain.value.cache_clear()
 print(k,'formats',list(R0),flush=True)
with gzip.GzipFile('balanced-grade-profiles.json.gz','wb',mtime=0)as f:f.write(json.dumps(OUT,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
Path('grade-input-hashes.json').write_text(json.dumps({'erk-accuracy-tree-conditioning-empirical/'+k:hashlib.sha256((S/k).read_bytes()).hexdigest()for k in ('tree_ad.py','cq-scores.json.gz')},sort_keys=True,indent=1)+'\n')
