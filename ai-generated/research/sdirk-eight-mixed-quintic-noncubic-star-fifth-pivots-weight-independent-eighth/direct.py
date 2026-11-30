"""Separate whole-parent and actual sixth coefficient reconstruction on all three control suffixes."""
from certify import *
from hashlib import sha256
if __name__=='__main__':
 here=Path(__file__).resolve().parent;ff=json.loads((here/'rational-height-components.json').read_text());m,v=PL[1];pre={};fs,rs,cs,g,o=prep()
 for j,u in enumerate(su(m)):
  pre[u]=li.full(m,v if j%2==0 else -v,u);assert pre[u]==[mr(z,m,u) for z in cs+rs]
 solve(m,v,ff,pre=pre,direct=True);ref=(here/'full-exact.txt').read_text()
 for k,data in TR.items():assert sha256(repr(data).encode()).hexdigest() in ref
 print('independent literal fifth masses, four sixth taps, and every open ν fiber agree',flush=True)
