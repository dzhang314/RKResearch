#!/usr/bin/env python3
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
from math import isqrt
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
    sys.argv=argv;sys.path.pop(0)
assert "All 21856 reflected interval comparisons separated" in log.getvalue()
sets,sep,center,val,groups,ra,at,D,nonzero=[data[k] for k in
    ("all_sets","sep","center","val","groups","ra","at","D","nonzero")]
A,B=Q(6,5),Q(3,10)
assert Q(1,4)-A/3+B/2==0 and Q(1,5)-A/4+B/3==0 and A*A-4*B==Q(6,25)
d=10**142; n=isqrt(6*d*d)
assert n*n<6*d*d<(n+1)*(n+1)
sqrt=center(f"{10*n+5}e-143","5e-143")
s=(6-sqrt)/10;t=(6+sqrt)/10
U=s**3*(2*t-s)/12;V=t**3*(2*s-t)/12
assert all(nonzero(v) for v in (s,t,1-s,1-t,s-t,U,V))
bound=Q(1,200) if direct else val(Q(1,200))
for j,g in enumerate(groups):
    a=center(g["a"],ra)
    assert nonzero(s-a) and nonzero(t-a)
    f=[at(D[k+1:],a) for k in range(6)]
    Hs,Ht=at(f,s)/U,at(f,t)/V
    assert nonzero(Ht-Hs)
    pole=(s*Ht-t*Hs)/(Ht-Hs)
    S=[1-v for v in sets[5-j]]
    assert all(sep(pole,w)>bound for w in S)
    print(f"Embedding {j+1}: one actual third-zero proposed pole separated from all {len(S)} reflected alternatives by >1/200.")
assert sum(map(len,sets))==368
print("All six third-zero forward poles, both clock orders, and 368 inverse comparisons covered.")
