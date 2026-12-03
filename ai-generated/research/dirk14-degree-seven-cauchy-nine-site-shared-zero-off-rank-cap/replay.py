#!/usr/bin/env python3
"""Actual independent off rank in the fixed nine-site shared-zero ingress."""
import contextlib
from hashlib import sha256
import io
from pathlib import Path
from runpy import run_path

here=Path(__file__).resolve().parent.parent
name="dirk14-degree-seven-cauchy-nine-site-shared-printed-zero"
path=here/name
assert sha256((path/"SHA256SUMS").read_bytes()).hexdigest()==(
    "ffab8b52e6e62e7ad97c55df4a3917003cc8b09734252b060ec651a51eaabee7")
for line in (path/"SHA256SUMS").read_text().splitlines():
    sh,file=line.split("  ")
    assert sha256((path/file).read_bytes()).hexdigest()==sh
buf=io.StringIO()
with contextlib.redirect_stdout(buf):
    d=run_path(str(path/"replay.py"))
assert buf.getvalue()==(path/"expected.txt").read_text()
u,bb=d["U0"],d["bb"]
assert bb("-1.378e-7")<u<bb("-1.376e-7")
P,Q,N=[d[k] for k in ("d0","Cphys","nu")]
dot=d["dot"]; check=d["check"]; det=d["det"]; ev=d["ev"]
PD=[x*t for x,t in zip(Q,P,strict=True)]
check(dot(N,P));check(dot(N,PD))
D=[d["reflect"](d["decode"](t)[:8])for t in (P,PD,d["high"])]
off=[d["Xn"][i]for i in (2,3,5)]
E=[[ev(a,x)for a in D]for x in off]
assert all(any(0 not in y for y in row[:2])for row in E)
assert 0 not in det(E)
print("The original high difference has strict live ninth contrast and gives independent rank at all three actual off sites.")
