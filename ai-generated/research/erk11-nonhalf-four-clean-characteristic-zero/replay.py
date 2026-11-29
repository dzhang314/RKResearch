#!/usr/bin/env python3
"""Characteristic-zero extension of the earlier fully checked real replay."""
import argparse
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

assert __debug__, "enable exact assertions"
parser=argparse.ArgumentParser()
parser.add_argument("--real-replay", type=Path, default=
    Path(__file__).resolve().parent.parent /
    "erk11-nonhalf-four-clean-real-exclusion/replay.py")
args=parser.parse_args()
with redirect_stdout(StringIO()) as log:
    G=run_path(str(args.real_replay))
assert "110 strict signs and 11 exact forbidden" in log.getvalue()

candidates=G['gg']
dy=G['dy']
D,Dlead,S,Dproj=(G[k] for k in ('DD','Dlead','SS','Dproj'))
L,EF,EB=(G[k] for k in ('L','EF','EB'))
ev=G['ev']
assert len(candidates)==43 and len(dy)==57

def nonzero_witness(z):
    for a,d in [('r',z.real),('i',z.imag)]:
        if d>0:
            return a+'+'
        if d<0:
            return a+'-'
    return ''

rejected=forbidden=0
for i,(fr,ir,xr) in enumerate(candidates,1):
    row=[]
    for fy,iy,yy in candidates:
        for label,E in [('L',L),('F',EF),('B',EB)]:
            code=nonzero_witness(ev(E,xr,yy))
            if code:
                row.append(label+code)
                rejected+=1
                break
        else:
            forbidden+=1
            if fr.degree()==fy.degree()==1:
                r0,y0=-fr[0]/fr[1],-fy[0]/fy[1]
                assert ev(D,r0,y0)==0
                row.append('Dq')
                continue
            assert (Dproj[0]%fr).is_zero()
            assert nonzero_witness(ev(Dlead,xr,yy))
            viable=[(fac,k) for fac,k,z in dy
                    if ev(D,xr,z).contains(0) and ev(S,xr,z).contains(0)]
            assert viable==[(fy,iy)]
            row.append('Dm')
    assert len(row)==43
    print(f"r {i:02}:"+' '.join(row))
assert rejected==1806 and forbidden==43
print("Complex closure: 1806 certified nonzero polynomial values; "
      "43 exact forbidden D=0 pairs; 0 unresolved.")
