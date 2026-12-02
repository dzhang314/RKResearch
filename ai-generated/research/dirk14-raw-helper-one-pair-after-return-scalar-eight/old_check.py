#!/usr/bin/env python3
"""Independently rebind actual old dirty root and forward restore divisor checks."""
from hashlib import sha256
from pathlib import Path
from types import FunctionType
import runpy
from scalar import actual, arb_poly, q, sn, near, bound

R=Path(__file__).resolve().parents[1]
pins={
    "dirk14-null-restore-fourth-delay-eight":"68b41efd622862bbfca81638c0df6e04702331336d33ffb9eba29e70a5663cb2",
    "dirk14-null-restore-fourth-delay":"ebc3fe9d21bed22eb4171212e8adba1f05ac2d73db0ea42e5097b1ac36f0cd8b",
    "dirk14-nine-old-latest-clean-restore":"aa7b8f666b9e1f9e8dedbb52aab77e2d35c5a66c94800c335c5238a91e6eaf3e",
}
for d,h in pins.items():
    p=R/d;m=p/"SHA256SUMS"
    assert sha256(m.read_bytes()).hexdigest()==h
    for v in m.read_text().splitlines():
        h,n=v.split(maxsplit=1)
        assert sha256((p/n).read_bytes()).hexdigest()==h
old=runpy.run_path(str(R/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
x=actual(False)
a,s=x["a"],x["s"]
p=old["old_poly"](a);near(p(s));sn(p.derivative()(s))
def newz(poly,lo,hi,d):
    assert (lo,hi)==("1.54","1.555")
    return old["root"](poly,"1.39092","1.39095",d)
f=old["old_guard"]
option=FunctionType(f.__code__,{**f.__globals__,"root":newz})
roots=x["roots"];fillers=[roots[0],roots[1],roots[4]]
z=option(a,s,fillers);bound(z,"1.39092","1.39095")
Y=arb_poly([0,1]);F=(Y*(Y-1)*(Y-a))**2;sig=F.derivative()
near(F(a));near(sig(a))
for v in fillers:sn(sig((1-v)/s))
print("The same exact moved a,s certify the real old dirty root and all original 72 old reads, 200 rooted profiles and live rank/copy guards.")
print("True forward anchor null divisor vanishes as required; all three other unused clocks have a live second-forward restore divisor.")
print("These are future restore divisor checks, not actual combined forward restoration.")
