#!/usr/bin/env python3
"""Validate the frozen 62-digit root and trace boxes by integer intervals."""
from fractions import Fraction
from pathlib import Path
import json

base = Path(__file__).resolve().parent
data = base.parent / "dirk11-thirteen-k3-unramified-9049"
coef = list(map(int, json.loads((data / "d360.json").read_text())))
traces = json.loads((data / "clock-numerators.json").read_text())
na, np = (list(map(int, traces[k])) for k in ("a_numerator", "p0_numerator"))
boxes = json.loads((base / "real-tuning-boxes.json").read_text())
D = 10**400
factor = 10**338
T = 49898940326153745887083539334598098849623833636168814344480370
intervals = [(4,9,5,11),(5,11,17,35),(17,35,1,2),(1,2,3,5),
             (3,5,5,8),(5,8,2,3),(13,19,11,16),(4,5,5,6),(8,9,9,10),(9,10,1,1)]

def mul(a, b):
    t = [u*v for u in a for v in b]
    return min(t)//D, -((-max(t))//D)

def scale(a, k):
    return tuple(sorted((a[0]*k, a[1]*k)))

def div(a, b):
    assert b[0]*b[1] > 0
    t = [Fraction(u*D, v) for u in a for v in b]
    low, high = min(t), max(t)
    return low.__floor__(), high.__ceil__()

def ev(p, a):
    out = (0, 0)
    for c in reversed(p):
        lo, hi = mul(out, a)
        out = lo+c*D, hi+c*D
    return out

def sign(p, x):
    lo, hi = ev(p, (x,x))
    return 1 if lo > 0 else -1 if hi < 0 else 0

assert len(coef) == 361 and len(boxes) == len(intervals) == 10
for i, ((z,a,p), (u,v,w,k)) in enumerate(zip(boxes, intervals), 1):
    z, a, p = (tuple(int(x)*factor for x in t) for t in (z,a,p))
    low, high = z
    assert u*D < v*low < v*high and k*high < w*D
    sl, sr = sign(coef, low), sign(coef, high)
    assert sl*sr == -1
    while high-low > 10**30:
        mid = (low+high)//2
        sm = sign(coef, mid)
        assert sm
        if sm == sl:
            low = mid
        else:
            high = mid
    x = low, high
    ell = scale(mul(ev([0,0,0,0,0,1], x), ev([1,-14,56,-84,42], x)), 132)
    ell4 = mul(mul(ell,ell),mul(ell,ell))
    fp = ev([j*c for j,c in enumerate(coef)][1:], x)
    av = div(ev(na,x), scale(mul(ell,fp), T**9))
    pv = div(ev(np,x), scale(mul(ell4,fp), 2*T**36))
    assert a[0] <= av[0] <= av[1] <= a[1]
    assert p[0] <= pv[0] <= pv[1] <= p[1]
    print(f"root {i}: exact bracket, enclosing a and p0 trace intervals verified")
