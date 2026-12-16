#!/usr/bin/env python3
"""Exact zero-scale affine obstruction for two non-old starts, any terminal."""
assert __debug__
from pathlib import Path
from runpy import run_path

p=Path(__file__).resolve().with_name("sdirk16-affine-linked-terminal-one-old-a-exclusion.py")
u,_,Ball,linked=run_path(str(p))["setup"](3584)
basis=[u[k] for k in ("R0","R1","R2")]
zero=u["zero"]
for j,precision in ((0,15),(3,7)):
    F,G=([R[k] for R in basis] for k in (j,4))
    A=[[zero]*i+P[::-1]+[zero]*(1-i) for P in (F,G) for i in range(2)]
    assert u["margin"](linked["numeric_det"](A))>(1<<precision)*Ball.unit
print("Zero-scale affine: both terminal quadratic resultants separate (>2^15, >2^7).",flush=True)
