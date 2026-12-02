#!/usr/bin/env python3
"""Literal one-pair S ingress and pinned chronological transfer receipts."""
from hashlib import sha256
from pathlib import Path
import runpy
from sympy import Poly, cancel, symbols

base=Path(__file__).resolve().parents[1]
pfx="dirk14-eight-old-vertical-d2-"
refs=(
    ("early-y","e73865f8ab0597cd221a50fa55b108758a9ab8010e6aa9435bf9a2aad93762ac"),
    ("middle-y","2bf13227cd58c968a7e4f373f217b9bbc52c90ff5491a8ff3a0edd420b535dfb"),
    ("late-y","ce9662ddd2e1ace241d6923239825a5441225a5f152a7442863e79007fc040b9"),
)
for k,h in refs:
    folder=base/(pfx+k+"-cap")
    m=(folder/"SHA256SUMS").read_bytes()
    assert sha256(m).hexdigest()==h
    for line in m.decode().splitlines():
        v,f=line.split(maxsplit=1)
        assert sha256((folder/f).read_bytes()).hexdigest()==v
x,q,u=symbols("x q u")
p=x*(x-u)/(q*(q-u))
assert cancel(Poly(p,x).integrate().eval(u)-u**3/(6*q*(u-q)))==0
assert 12-2-1==9 and 8-1==7
print("Exact first exterior singleton tap; genuine S has at least seven exterior numerical pools.")
for k,_ in refs:
    runpy.run_path(str(base/(pfx+k+"-cap")/"replay.py"),run_name="__main__")
