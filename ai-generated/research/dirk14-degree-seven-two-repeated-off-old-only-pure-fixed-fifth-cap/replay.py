#!/usr/bin/env python3
"""The unique fixed fifth row fails all three original marked reads."""
import contextlib
from hashlib import sha256
import io
from pathlib import Path
from runpy import run_path

here=Path(__file__).resolve().parent.parent
head="dirk14-degree-seven-two-repeated-off-old-only-pure-four-head"
pins={
    head:"292c433f68b2a0c87c6257a317cf04bf2459d76f0075ac2a56cf09d9765e6cfa",
    "dirk14-degree-seven-five-shared-first-off-timing":
        "e5200c7fd35ac57b6aa10b159d5ab6fcf9d04cf15268fbd512c156cea24f979f",
    "dirk14-degree-seven-five-shared-usable-donor-lemma":
        "ac8565985b930a520e7d0610077c7c78faf984d7a329c173d0c395777ebde728",
    "dirk14-causal-linear-scalar-compression":
        "2819888cff02bc51ec7846d56473900bc4d26d5ebbfecb8352ce3d15dc2fc8db",
}
for leaf,wanted in pins.items():
    path=here/leaf
    assert sha256((path/"SHA256SUMS").read_bytes()).hexdigest()==wanted
    for line in (path/"SHA256SUMS").read_text().splitlines():
        sh,file=line.split("  ")
        assert sha256((path/file).read_bytes()).hexdigest()==sh
buf=io.StringIO()
with contextlib.redirect_stdout(buf):
    s0=run_path(str(here/head/"replay.py"))
assert buf.getvalue()==(here/head/"expected.txt").read_text()
bb,w,s,qq,hw,row,df,aff,hs,dot,test=[s0[k]for k in
    ("bb","w","s","qq","hw","row","df","aff","Hs","dot","test")]
K3,K4,K5,G,U,V=[s0[k]for k in ("K3","K4","K5","G1","U1","U2")]
x=w/s
Xs=qq+[x]
h=hw/s**3
assert bb(".08126")<h<bb(".08127")
ds={2:h,3:h*aff(qq[1:3],K3,x),4:h*aff(qq[1:4],K4,x),5:h*aff(qq[1:],K5,x)}
a=row(Xs,x,ds)
for j in range(6):
    test(df(a,x,Xs,j)-ds.get(j,bb(0)))
H=hs+[h]
f=[dot(a,[x0**j*y for x0,y in zip(Xs,H)])-h*aff(qq[1:j+3],p,x)
   for j,p in enumerate([G,U,V])]
for value,(lo,hi) in zip(f,[("-.03836","-.03835"),("-.00585","-.00584"),("-.00105","-.00104")],
                         strict=True):
    assert bb(lo)<value<bb(hi)
print("All six original scalar outputs fix the fifth row; each of its three actual marked reads fails strictly.")
