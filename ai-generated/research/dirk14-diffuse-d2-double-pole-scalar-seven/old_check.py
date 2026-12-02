#!/usr/bin/env python3
"""Old rank and actual later divisor guards on same scalar branch."""
from fractions import Fraction as F
from math import comb
from hashlib import sha256
from pathlib import Path
from types import FunctionType
import runpy
from flint import arb, arb_poly, ctx
ctx.dps=220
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
o=runpy.run_path(str(R/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
a,s=arb(2),arb("1/3")
p=o["old_poly"](a)
j6=list(map(F,("4/429","-24/143","150/143","-40/13","60/13","-24/7","1")))
mo=[sum(j6[j]*comb(j,k)for j in range(k,7))*F((-1)**k,k+1)for k in range(7)]
l=(7*F(2)**2-7*2+2)/210
la=F(2)**5*(2*F(2)**2-7*2+7)/210
assert sum(c*(la-l*2**(k+1))*F(1,3)**k for k,c in enumerate(mo))==0
assert 0 in p(s) and abs(p(s))<arb("1e-90")
assert 0 not in p.derivative()(s)
def newz(f,lo,hi,d):
    assert (lo,hi)==("1.54","1.555")
    return o["root"](f,"1.47408","1.47409",d)
u=o["old_guard"]
u=FunctionType(u.__code__,{**u.__globals__,"root":newz})
# These outward boxes cover the four scalar-polynomial roots certified by replay.py.
f=[arb(c,r)for c,r in ((".08985",".000010000001"),(".506555",".000015000001"),
                       (".821",".000020000001"),(".94262",".000020000001"))]
z=u(a,s,f)
assert arb("1.47408")<z<arb("1.47409")
Y=arb_poly([0,1]);k=(Y*(Y-1)*(Y-2))**2
assert k(a)==0 and k.derivative()(a)==0
for x in f: assert 0 not in k.derivative()((1-x)/s)
print("The original a=2,s=1/3 old bank and live selected real root satisfy all canonical 72 reads, 200 profiles, rank and copy guards.")
print("The exact anchor has a null first-forward divisor and all four other unused new clocks have live second-forward restore divisors.")
print("This does not construct the remaining actual forward restores.")
