#!/usr/bin/env python3
"""Replay the moving old bank and actual restore divisors at the new common root."""
from hashlib import sha256
from pathlib import Path
from types import FunctionType
import runpy

from replay import main, q, sn, near, bound, arb_poly

R=Path(__file__).resolve().parents[1]
pins={
    "dirk14-null-restore-fourth-delay-eight":"68b41efd622862bbfca81638c0df6e04702331336d33ffb9eba29e70a5663cb2",
    "dirk14-null-restore-fourth-delay":"ebc3fe9d21bed22eb4171212e8adba1f05ac2d73db0ea42e5097b1ac36f0cd8b",
    "dirk14-nine-old-latest-clean-restore":"aa7b8f666b9e1f9e8dedbb52aab77e2d35c5a66c94800c335c5238a91e6eaf3e",
}
for d,h in pins.items():
    p=R/d
    m=p/"SHA256SUMS"
    assert sha256(m.read_bytes()).hexdigest()==h
    for v in m.read_text().splitlines():
        h,n=v.split(maxsplit=1)
        assert sha256((p/n).read_bytes()).hexdigest()==h
old=runpy.run_path(str(R/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
x=main(False)
a,s=x["ao"],x["so"]
sn(s); sn(a-1)
g=old["old_poly"](a)
near(g(s))
sn(g.derivative()(s))

# Reuse the pinned exact generic old formulas with a new real
# isolating bracket for the selected eighth old clock.
def newz(p,lo,hi,d):
    assert (lo,hi)==("1.54","1.555")
    return old["root"](p,"1.45090","1.45092",d)
f=old["old_guard"]
option=FunctionType(f.__code__,{**f.__globals__,"root":newz})
z=option(a,s,x["rr"])
bound(z,"1.45090","1.45092")
P=arb_poly([0,1])
F=(P*(P-1)*(P-a))**2
sg=F.derivative()
near(F(a));near(sg(a))
for y in x["rr"]:sn(sg((1-y)/s))
print("The same certified a,s bind a live old quadratic, original 72 old reads and 200 rooted profiles with the old rank and copy guards.")
print("First-forward null restore is automatic at the actual a; every unused scalar filler has a live second-forward restore divisor.")
print("No actual remaining forward restoration or W7 completion is inferred from these divisors.")
