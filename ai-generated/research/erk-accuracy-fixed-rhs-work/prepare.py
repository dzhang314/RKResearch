import argparse
from pathlib import Path
import workload as w
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--design-only',action='store_true');a=p.parse_args()
R,T,M,F,H=w.load(a.repo)
D=w.design(R,T,M);w.dump(w.L/'design.json',D);w.dump(w.L/'input-hashes.json',H)
print('Frozen',len(T),'methods',len(M),'models',sum(len(m['stateIDs'])for m in M),'states',w.BUDGETS,flush=True)
if not a.design_only:
 out=[]
 for m in M:
  z={}
  for i in m['stateIDs']:
   r=F[m['id'],i]if m['sourceBlock']=='geometric-continuum'else w.ref_native(m,i)
   assert w.Q(r['radiusUpper'])<w.Q(1,10**54)
   z[str(i)]=r
   print(m['id'],i,r['radiusFloat'],r['kind'],flush=True)
  out.append({'id':m['id'],'references':z})
 w.wr(w.L/'references.json.gz',out)
