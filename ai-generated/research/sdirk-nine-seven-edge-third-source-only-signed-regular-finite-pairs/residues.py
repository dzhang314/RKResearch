"""Read all actual base projection factors; rerun the full joint higher physical controls."""
from pathlib import Path
from functools import reduce
from itertools import combinations
from hashlib import sha256
from flint import nmod_poly as P
import gzip,json,sys,subprocess
R=Path(__file__).resolve().parent.parent;proj=R/'sdirk-nine-seven-edge-third-joint-second-clock-cover';simp=R/'sdirk-nine-seven-edge-third-simple-second-clock-fibres-excluded';bound=R/'sdirk-nine-seven-edge-third-boundary-second-clock-excluded'
for p in (65537,786433):
 rr=[P(f,p)for f in json.loads(gzip.decompress((proj/f'projection-{p}.json.gz').read_bytes()))];dd=(2,2,2,8,1,2);caps=[12*210+60*sum(dd[i]for i in J)-780 for J in combinations(range(6),5)]
 assert all(f.degree()<=d for f,d in zip(rr,caps))and rr[2].degree()==caps[2]==2280
 G=reduce(lambda x,y:x.gcd(y),rr);pts=sorted((f.degree(),e)for f,e in G.factor()[1]);assert sum(j for j,e in pts if e==1)==464 and sum(j for j,e in pts if e==24)==3 and len({e for j,e in pts})==2
 print('full six base eliminants with all multiplicities',p,[f.degree()for f in rr],pts)
for parent,script,target in ((simp,'fibres.py','full-fibres.txt'),(simp,'direct.py','direct-literal.txt'),(bound,'carrier.py','full-exact.txt'),(bound,'direct.py','direct-literal.txt')):
 out=subprocess.check_output([sys.executable,'-Bu',str(parent/script)],cwd=parent);assert out==(parent/target).read_bytes()
 print(parent.name,script,sha256(out).hexdigest())
