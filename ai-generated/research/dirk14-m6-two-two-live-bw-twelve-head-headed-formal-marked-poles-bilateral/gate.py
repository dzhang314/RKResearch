#!/usr/bin/env python3
"""Complete exact-coefficient and real interval separation of the five guarded placements."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
import sys,contextlib,io,runpy,json
from marked_coeffs import make
mode=sys.argv[1]; direct=mode=="direct"
here=Path(__file__).resolve().parent
roots=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
def pin(name):
    return next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
                sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==pins[name])
old=pin("dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-four-poles-bilateral-exclusion")
field=pin("dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-four-inverse-poles")
D, pols, digest, (Z,V,guards)=make(direct,field)
print(f"Degrees [17,17,18,18], all rational denominator/GCD guards checked; exact field SHA256 {digest}.",flush=True)
assert digest=="34e90341c8c5dcd603143fcaf60e87544adfa4735ad4f73cbfb3fa6f543dfbbe"
last=sys.argv[:]
sys.path.insert(0,str(old))
sys.argv=[str(old/"gate.py"),mode]
try:
    with contextlib.redirect_stdout(io.StringIO()) as prior:
        prev=runpy.run_path(str(old/"gate.py"))
finally:
    sys.argv=last
    sys.path.pop(0)
assert "every pair separated" in prior.getvalue()
# Both original enclosers reuse their outward rational, or Arb, primitives.
at,center,nonzero,root_cover,sep=[prev[k] for k in ("at","center","nonzero","roots","sep")]
val=prev["val"]
groups=prev["groups"]; ra=prev["ra"]
sets=prev["sets"]
assert len(sets)==6 and [len(s) for s in sets]==[26,26,30,22,26,30]
W=json.loads((here/"centers.json").read_text())
radius=W["radius_x"]; mats=W["embeddings"]
assert len(mats)==6 and all(len(m)==4 for m in mats)

def checked_rational(f,x):
    den=at(f.q,x)
    assert nonzero(den)
    return at(f.p,x)/den

all_sets=[]
expected_cols=[[9,9,10,18],[9,9,8,14],[9,9,14,14],[7,7,4,10],[7,7,10,10],[3,3,4,4]]
for j,(group,box_group) in enumerate(zip(groups,mats)):
    a=center(group["a"],ra)
    fi=[at(D[i+1:],a) for i in range(6)]
    new=[]; cols=[]
    for m,(coeff,boxes) in enumerate(zip(pols,box_group)):
        p=[at(c,a) if c else val(0) for c in coeff]
        assert len(p)==[18,18,19,19][m] and nonzero(p[-1])
        root_cover(p,boxes,radius)
        count=0
        for c0,c1 in boxes:
            if Q(c1):continue
            x=center(c0,radius)
            assert all(nonzero(checked_rational(g,x)) for g in guards)
            z=[checked_rational(l,x) for l in Z]
            v=[checked_rational(l,x) for l in V]
            assert all(nonzero(l) for l in z+v)
            t=a/z[m]
            i,k,l=[n for n in range(4) if n!=m]
            hi=at(fi,t*z[i])/v[i]
            hk=at(fi,t*z[k])/v[k]
            assert nonzero(hk-hi), (j,m,c0)
            new.append(t*(z[i]*hk-z[k]*hi)/(hk-hi))
            count+=1
        cols.append(count)
    assert cols==expected_cols[j], (j,cols)
    all_sets.append(sets[j]+new)
    print(f"Embedding {j+1}: confirmed real placement counts {[len(sets[j]),*cols]}; every first two unmarked value difference is nonzero.",flush=True)
bound=Q(1,3000) if direct else val(Q(1,3000))
n=0
for j,S in enumerate(all_sets):
    T=[1-v for v in all_sets[5-j]]
    assert all(sep(v,w)>bound for v in S for w in T),j
    n+=len(S)*len(T)
    print(f"Embedding {j+1}: {len(S)} by {len(T)} real necessary pole intervals; reflected distance >1/3000.",flush=True)
assert n==21856
print(f"All {n} reflected interval comparisons separated. No constant or finite common affine head denominator.")
