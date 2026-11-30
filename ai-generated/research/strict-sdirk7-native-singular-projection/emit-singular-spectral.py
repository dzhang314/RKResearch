#!/usr/bin/env python3
"""Emit the exact Lean source from the independent polynomial receipt."""
import json,sys
from pathlib import Path
src=Path(sys.argv[1])
dest=Path(sys.argv[2])
def arr(x):return json.dumps(x,separators=(',',':'))
def packed_poly(x):
    return 'singularDecodePower '+arr(';'.join(','.join(str(t) for t in r) for r in x))
def packed_box(x):return '['+','.join(packed_poly(w) for w in x)+']'
hdr='''module
public import SDIRKSevenSingularSpectralProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

set_option maxRecDepth 8192
set_option maxHeartbeats 0
'''
tail='''end RKResearch.Certified.MixedResidue.AAFour
end
'''
for row in json.loads(src.read_text()):
    f=row['front']
    proj={'norm':row['norm'],'degree30':row['z30'],**{f'stride{i}':q for i,q in zip((2,1,0),row['quartics'])},
          'qWeight':row['qWeights'],'pWeight':row['pWeights']}
    g,(a,b)=row['quarticReads']
    t=hdr+'\n'+f'def singularProj{f} : SingularProjectionCertificate where\n'
    for k,x in proj.items():
        val=packed_box(x) if k in ('qWeight','pWeight') else arr(x)
        t+=f'  {k} := {val}\n'
    t+='\n'
    for q in g:
        t+=f'def singularQuart{f}{q["stride"]} : SingularQuarticRead where\n'
        for k,x in q.items():
            if k!='stride':
                val=packed_poly(x) if isinstance(x,list) else arr(x)
                t+=f'  {k} := {val}\n'
        t+='\n'
    t+=f'''def singularGap{f} : SingularGapCertificate where
  const := {packed_poly(a)}
  lead := {packed_poly(b)}
  reads i := if i=0 then singularQuart{f}2 else if i=1 then singularQuart{f}1 else singularQuart{f}0

'''+tail
    (dest/f'SDIRKSevenSingularSpectral{f}Data.lean').write_text(t)
