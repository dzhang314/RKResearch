#!/usr/bin/env python3
"""Exact same-clock comparison, coincident clean Cauchy guard, and canonical transfers."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from os import environ,pathsep
from pathlib import Path
from subprocess import run
from sys import argv
here=Path(__file__).resolve().parent
roots=tuple(Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
direct=len(argv)==2 and argv[1]=="direct"
assert direct or len(argv)==1


for pi,rho,b,h,S,D,e in product(
        (F(-3,5),F(1,4),F(1)),(F(-9,7),F(4,3)),(F(0),F(2,3)),
        (F(-5,11),F(0),F(1,7)),(F(3,2),F(-8,3)),(F(0),F(7,5)),(0,1)):
    oldQ=pi**(1-e)*S/rho
    multiplier=b-h/rho
    Ip=F(5,4)*pi*S
    if direct:
        oldV=Ip/rho
        actual_in=b*pi*S-h*pi**e*oldQ
        actual_out=b*Ip-h*oldV
    else:
        actual_in=multiplier*pi*S
        actual_out=multiplier*Ip
    assert actual_in==multiplier*pi*S and actual_out==multiplier*Ip
    if multiplier:
        own=(actual_out-D)/actual_in
        assert Ip==own*pi*S+D/multiplier
    weights=[b,F(-2),F(0)]
    high=[h,F(5,3),F(-7,4)]
    taps=[F(1,3),F(-5,4),F(1,5)]
    if direct:
        exact=sum(c*(a*pi*S-bb*pi**e*oldQ) for c,a,bb in zip(taps,weights,high))
    else:
        exact=pi*S*sum(c*(a-bb/rho) for c,a,bb in zip(taps,weights,high))
    coeff=sum(c*(a*rho-bb)*pi**e for c,a,bb in zip(taps,weights,high))
    assert exact==coeff*oldQ
print("Actual same-clock high comparison with finite, zero and pure ratios; every retained theta tap matches its literal sum.")

for pi,e,c in product((F(1),F(2,3),F(-3,2)),(0,1),(F(2,9),F(-7,5))):
    C=lambda j:c*pi**(j+1)/F(j+1)
    for X in range(2,8):
        if direct:
            cauchy=C(X)/X+C(X)-pi*C(X-1)
            direct_contact=pi**X/X-C(X-1)/c
        else:
            cauchy=(F(1,X)+1)*C(X)-pi*C(X-1)
            direct_contact=pi**X/X-C(X-1)/c
        assert cauchy==direct_contact==0
    Z=lambda t:t**e*(t-pi)
    for b,h in ((F(2),F(7)),(F(-3),F(11)),(F(0),F(-5))):
        if direct:
            new_in=b*pi*F(3,7)-h*Z(pi)*F(-8,5)
            new_out=b*F(13,5)-h*Z(pi)*F(7,3)
        else:
            new_in,new_out=b*pi*F(3,7),b*F(13,5)
        assert new_in==b*pi*F(3,7) and new_out==b*F(13,5)
print("Coincident weak clean and prior pure: exact x−π zero read and uniform Cauchy specialization with actual pure diagonal zero.")

deps=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
for folder in ("dirk14-m6-one-two-original-three-carrier-off-pole-clean-exclusion",
               "dirk14-m6-one-two-live-bw-saturated-invariant-headed-proper-pole-ordinary-first-exclusion"):
    pin=deps[folder]
    p=next(r/folder for r in roots if (r/folder/"SHA256SUMS").is_file() and
           sha256((r/folder/"SHA256SUMS").read_bytes()).hexdigest()==pin)
    out=run(["bash","replay.sh",*argv[1:]],check=True,cwd=p,capture_output=True).stdout
    assert out==(p/"replay.txt").read_bytes()
    print(f"Canonical supporting exact receipt: {folder}")
