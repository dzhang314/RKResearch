"""Independent physical four-head, projected ordinary-mass and literal sixth-stage checks at every control suffix."""
from certify import *
from hashlib import sha256
sha256hex=lambda z:sha256(repr(z).encode()).hexdigest()
import direct_literal as li
if __name__=='__main__':
 here=Path(__file__).resolve().parent;fs=series(0);fac=json.loads((here/'rational-height-components.json').read_text());p,v=PL[1];pre={};extra={};keep=[]
 for ff,e in fac:
  if (len(ff)-1,ff[-1],e) in ((81,1,1),(27,205,3),(12,1,9),(9,10,6)):
   mf=sorted(nmod_poly(ff,p).factor()[1],key=lambda a:(a[0].degree(),key(a[0])));keep.append((-int(next(a for a,k in mf if a.degree()==1)[0]))%p)
 for j,u in enumerate(roots(p)):
  sv=v if j%2==0 else -v;pre[u]=li.full(p,sv,u);assert pre[u]==[mr(f,p,u) for f in fs]
  for t in keep:extra[u,t]=li.build(p,sv,u,t,True);assert len(extra[u,t])==17
 verify(p,v,fs,fac,pre=pre,extras=extra);ref=(here/'full-exact.txt').read_text()
 for (p,n,k),ls in TR.items():assert sha256hex(ls) in ref
 print('all suffix embeddings: direct literal four-node interpolation, cardinal masses, sixth predecessor taps and compensated ν fibers match',flush=True)
