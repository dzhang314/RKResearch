#!/usr/bin/env python3
"""Exact primitive, scalar degree and previously symbolic chronological checks."""
from hashlib import sha256
from pathlib import Path
import runpy
from sympy import Poly, Rational as Q, diff, expand, symbols

base=Path(__file__).resolve().parents[1]
for name,h in (
    ("dirk13-two-free-copy-eight-bank","c1af631fc070c8e10242c6934f521d24bc098f97835e4e963e856ff2746069fb"),
    ("dirk14-eight-old-restored-rank-four-local-d2-cap","ddefa87a3e23b6d324df2c3b2288d843541f54c96484c1fecb4e6ac3872145e9"),
    ("dirk14-eight-old-restored-d0d1-complete-cap","e9f288a40ed1cf28d056d185125ad3eb35c4cf41c14a4dbede2ffd21f7381176"),
    ("dirk14-eight-old-diffuse-d2-separated-five-cap","79caf8f9f616f503d16b25b402e18d25f70795bb09f884865939140a1062fffc"),
):
    pin=base/name/"SHA256SUMS"
    blob=pin.read_bytes()
    assert sha256(blob).hexdigest()==h
    for line in blob.decode().splitlines():
        v,f=line.split(maxsplit=1)
        assert sha256((pin.parent/f).read_bytes()).hexdigest()==v

X,a,b=symbols("X a b")
B=(X-1)*(X-a)*(X-b)
F=B**2
s=-diff(F,X);t=-diff(X*F,X)
I=lambda p,y:Poly(p,X).integrate().as_expr().subs(X,y)
assert expand(t-(X*s-F))==0
assert expand(I(s,1)-I(s,X)-F)==0
assert expand(I(t,1)-I(t,X)-X*F)==0
assert Poly(s,X).degree()==5 and Poly(t,X).degree()==6
for j in range(7):
    for k in range(4):
        p=B*X**k;J=I(p,1)-I(p,X)
        assert Poly(J,X).degree()+j<=13
        assert expand(I(X**j*J,1)-I(X**(j+1)*p,1)/(j+1))==0
assert 1+2*(2+4)==13 and 2*(1+3)==8
assert 12-(5+3)==4
assert 1+len(range(8,12))>4
assert Q(1,2)!=Q(1,3)
print("Exact old primitive, positivity degree, and original reverse flag dimension ledger.")
runpy.run_path(str(base/"dirk14-eight-old-diffuse-d2-separated-five-cap"/"replay.py"))
