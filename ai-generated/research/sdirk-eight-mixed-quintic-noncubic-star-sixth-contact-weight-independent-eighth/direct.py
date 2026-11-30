from sixth import *
from literal_sixth import full
import literal_pivots as lp
from hashlib import sha256
if __name__=='__main__':
 here=Path(__file__).resolve().parent;ff=json.loads((here/'rational-height-components.json').read_text());m,v=2711,972;us=sorted((-int(f[0]))%m for f,e in nmod_poly([2,-1,-4,1],m).factor()[1]);pre={};w,rs,g=alpha()
 for j,u in enumerate(us):
  vv=v if j%2==0 else -v;z=full(m,vv);q=lp.full(m,vv,u)[2:];pre[u]=[z]+q;assert pre[u]==[mr(f,m,u) for f in (w,*rs)]
 solve(m,v,ff,pre=pre);ref=(here/'full-exact.txt').read_text()
 for k,data in TR.items():assert sha256(repr(data).encode()).hexdigest() in ref
 print('literal four-weight solved sixth residual is constant after genuine head pad, all suffixes covered',flush=True)
