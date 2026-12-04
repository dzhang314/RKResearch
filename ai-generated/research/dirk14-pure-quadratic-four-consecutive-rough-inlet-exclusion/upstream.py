from pathlib import Path
import hashlib,sys
p=Path(__file__).resolve().parents[1]/'dirk14-seven-row-four-rough-forward-inlet-rigidity'
assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='01acdcddd79747323eca0bb1eddb3a53bd671819f142bbe8b018c5c17f7b1e42'
for line in (p/'SHA256SUMS').read_text().splitlines():
 digest,name=line.split();assert hashlib.sha256((p/name).read_bytes()).hexdigest()==digest
sys.path.insert(0,str(p))
from sevengatesfinal import ctx,K,c,r,x,y,z,e,one,zero,hull,mom,ev,interp,quad,lin,prodv,h,fr,f1,fx,ka,bb,ll,ys,fy,subrat
