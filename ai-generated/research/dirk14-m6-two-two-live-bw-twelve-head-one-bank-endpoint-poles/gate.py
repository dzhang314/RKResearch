#!/usr/bin/env python3
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
import contextlib,io,runpy,sys
mode=sys.argv[1];direct=mode=="direct"
here=Path(__file__).resolve().parent
roots=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
name="dirk14-m6-two-two-live-bw-twelve-head-headed-formal-marked-poles-bilateral"
parent=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
            sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==pins[name])
argv=sys.argv[:]
sys.path.insert(0,str(parent));sys.argv=[str(parent/"gate.py"),mode]
try:
    with contextlib.redirect_stdout(io.StringIO()) as log:
        data=runpy.run_path(str(parent/"gate.py"))
finally:
    sys.argv=argv; sys.path.pop(0)
assert "All 21856 reflected interval comparisons separated" in log.getvalue()
sets,sep,center,val,groups,ra=[data[k] for k in ("all_sets","sep","center","val","groups","ra")]
assert [len(s) for s in sets]==[72,66,76,50,60,44] and sum(map(len,sets))==368
bound=Q(1,1000) if direct else val(Q(1,1000))
for j,(S,g) in enumerate(zip(sets,groups),1):
    a=center(g["a"],ra)
    assert all(sep(v,w)>bound for v in S for w in (val(0),val(1),a))
    print(f"Embedding {j}: {len(S)} necessary intervals, all more than 1/1000 from zero, unit and its fixed proper a.")
print("All 368 necessary intervals checked against the three forbidden real poles.")
