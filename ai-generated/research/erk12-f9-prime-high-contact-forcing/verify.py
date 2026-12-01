"""Complete exact actual F9 prime-source ranks through ten."""
from pathlib import Path
from hashlib import sha256
from runpy import run_path
import os
from fractions import Fraction as Q
ROOT=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
f=ROOT/'erk12-twenty-f9-r4-radau-eleven'/'profiles.py'
assert sha256(f.read_bytes()).hexdigest()=='d5ccd2d94f75161bfcf4e0430e335f2e6eb42c89c4d67ae229a77f6d6ed69adb'
P=run_path(str(f))
counts=(20,28,47,83,142)
ranks=(2,4,5,6,7)
seen=[]
K=[Q(0),Q(1),Q(-3),Q(2)]
for m,c,r in zip(range(6,11),counts,ranks,strict=True):
    W=[t for t in P['levels'][m] if all(P['size'](u)<=5 for u in t)]
    assert len(W)==c
    rows=[P['rho'](t,11)for t in W]
    assert all(not any(p[m:]) for p in rows)
    assert all(not P['subst'](p,z) for p in rows for z in (Q(0),Q(1,2),Q(1)))
    seen.extend(rows)
    assert P['rank'](seen)==r
    if m>=7:
        U=[[Q(0)]*j+K+[Q(0)]*(7-j)for j in range(r)]
        assert P['rank'](seen+U)==r
    print('prime grade',m,'original count',c,'cumulative actual span rank',r)
print('actual capped ranks for reverse len 1,2,3,4,5: 7,6,5,4,2; all sources vanish at literal forward contacts')
