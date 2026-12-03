#!/usr/bin/env python3
"""Cardinal cancellation for the diffuse repeated-exterior head transfer."""
from hashlib import sha256
from pathlib import Path
import sympy as S

root=Path(__file__).resolve().parent.parent
prefix="dirk14-degree-seven-five-shared-"
for name,sha in (
    ("first-free-cap","365cd81e087a232d057606276feebf4a981705094fb144d9b68842ae9fd7c600"),
    ("middle-free-cap","4e4cc3d883052b9cb3e2f7c3f526095a9cc46006b8655e655bc232d5d4bdc14b"),
    ("fifth-free-cap","cd42273b1797b46fa6dbf14e1ec471eda79c8237f27bc2d494a0172ff0ae592f"),
    ("usable-donor-lemma","ac8565985b930a520e7d0610077c7c78faf984d7a329c173d0c395777ebde728"),
):
    assert sha256((root/(prefix+name)/"SHA256SUMS").read_bytes()).hexdigest()==sha
x,q,r,f,W,D,b,c,h=S.symbols("x q r f W D b c h")
Qnd=x*(x-r)*D
Q8d=(x-q)*Qnd
lim=W*Q8d*f
zeta=-W*f-b/((q-x)*Qnd)
assert S.cancel(zeta*D-(b-lim)/(x*(x-q)*(x-r)))==0
Lfree=b-c*x*(x-q)*(x-r)/h
assert S.cancel(c*x*(x-q)*(x-r)/(b-Lfree)-h)==0
print("The exact original cardinal cancellation leaves the virtual five-share head factors and free final amplitude.")
