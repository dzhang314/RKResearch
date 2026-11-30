"""Rebuild mass and physical sixth-shape constraints from literal stage values; check all 102 local images."""
import nc_full_literal as lit
from certify import *
@lru_cache(None)
def get_section(m,v,u,t):
 vals=lit.section(m,v,u,t,True)
 if vals is None:
  # The degree-six height specializes one rear clock to a star clock. The required
  # values are polynomial limits in t, not evaluations through a zero denominator.
  assert (m,u,t) in ((977,591,381),(2711,2416,474));vals=[sAt(z,m,t) for z in lit.full(m,v,u)]
 else:
  assert len(vals)==38
  if (m,u,t)==(977,613,156):
   F,A,G,o=elems();assert vals[6:]==[smode(co(q,2,j),m,u,t,3) for q in F+alt() for j in range(q.degrees()[2]+1)]
 return vals
def direct():
 F,A,G,o=elems();m=5023;us,v=prime_data(m)
 for j,u0 in enumerate(us):
  w=lit.full(m,v if j%2==0 else -v,u0);assert w==[mr(q,m,u0) for q in A]
 cases=json.loads((here/'terminal-components.json').read_text());sol(cases,get_section);n,s=lean();assert (here.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')).read_text()==s
 print('six full direct cardinal and actual shape arrays at each cubic conjugate; two literal local controls per original irreducible',flush=True)
if __name__=='__main__':direct()
