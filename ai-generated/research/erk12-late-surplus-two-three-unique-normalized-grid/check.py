#!/usr/bin/env python3
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
p=Path(__file__).resolve().parent.parent/'erk12-late-surplus-two-three-zero-tap-exclusion'/'check.py'
sp=spec_from_file_location('zero_tap',p);m=module_from_spec(sp);sp.loader.exec_module(m)
for i in (0,1):
    m.guards=[]
    H=m.KK(m.hlist[i])
    hs=[H.raw(q)[0] for q in m.Rpol];rr=H.gcd(*hs)
    assert len(rr)-1==[0,6][i]
    H.do(True)
H=m.KK(m.hlist[2]);raw=H.gcd(*[H.raw(q)[0] for q in m.Rpol]);assert len(raw)==11
fac,rem=H.K.quo(raw,H.gcd(raw,H.K.tr([c*(i+1) for i,c in enumerate(raw[1:])])));assert not rem
assert H.K.mon(fac)==[-H.one,H.one]
print('last small field: full r-gcd degree ten and its only geometric root is the excluded literal r=1; no second-tenth or discriminant guard')
