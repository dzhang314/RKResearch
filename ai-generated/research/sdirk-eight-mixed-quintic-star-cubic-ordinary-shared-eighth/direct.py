"""Independent whole symmetric input reconstruction and alternate final exact-field calibration."""
import literal
from solve import *
from pathlib import Path
import json
if __name__=='__main__':
 p,v,u=65521,181,34073;here=Path(__file__).resolve().parent;fac=json.loads((here/'rational-heights.json').read_text());parents=literal.full(p,v,u);di=[literal.digest(z) for z in parents];assert 'third-place full parent digests '+repr(di) in (here/'full-exact.txt').read_text().splitlines()
 for vv in (v,-v):
  n,rs=solve(p,vv,u,fac,True,parents);assemble(p,n,rs,'star'+('Plus' if vv>0 else 'Minus')+'Alternate','trueCubicSharedFifth')
 print('independent four-nonhole interpolation, all three original terminal fields and every active-product denominator checked',flush=True)
