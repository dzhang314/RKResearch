#!/usr/bin/env python3
"""The exact centered input cannot gain a second distinct nonflat proper label."""
from hashlib import sha256
from pathlib import Path
import runpy
from sympy import Poly, cancel, symbols

base=Path(__file__).resolve().parents[1]
leaf=base/"dirk14-eight-old-off-diffuse-one-proper-repeat-cap"
m=(leaf/"SHA256SUMS").read_bytes()
assert sha256(m).hexdigest()=="0f2cd80c5a77a79f10443836d171da37614d35d6e9925a5a9480567ff3e66008"
for line in m.decode().splitlines():
    h,f=line.split(maxsplit=1)
    assert sha256((leaf/f).read_bytes()).hexdigest()==h
X,y,w,a=symbols("X y w a")
p=(X-w)*a*X*(1-5*X/w+5*X**2/w**2)/6
J=Poly((X-y)*p,X).integrate().eval(y)
assert cancel(J+a*y**3*(y-w)**3/(36*w**2))==0
print("The true double-centered pure integral excludes a second different nonflat proper repeat.")
d=runpy.run_path(str(leaf/"replay.py"))
rr,ww,zz,kk,V=[d[x] for x in ("r","w","z","k","V")]
v0=V.get((0,),d["F"].zero)
assert 5*ww*v0==12*rr*zz*(ww*ww-5*ww+5)*kk
print("The exact true origin coefficient is nonzero after a first unequal proper return.")
