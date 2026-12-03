#!/usr/bin/env python3
"""Propose centers only. Separate validation routines certify every relevant root."""
import flint as F
import json
from pathlib import Path
from inputs import load,residual,scales
D=load("fast")
F.ctx.prec=960
def at(v,x):
    r=F.arb(0)
    for c in v[::-1]:r=r*x+F.arb(str(c))
    return r
def ordered(p,tol):
    return sorted(F.acb_poly(p).roots(F.arb(tol),2200),
                  key=lambda z:(float(z.real),float(z.imag)))
def pair(z,n):
    return [z.real.mid().str(n,radius=False,more=True),
            '0' if z.imag.contains(0) else z.imag.mid().str(n,radius=False,more=True)]
A=ordered([int(v) for v in D["D"]],"1e-213")
groups=[]
for az in A:
    assert az.imag.contains(0)
    a=az.real
    xs=ordered(residual(D,a,at),"1e-128")
    ans=[]
    for x in xs:
        e={"x":pair(x,110)}
        if x.imag.contains(0):
            c=scales(D,a,x.real,at,D["b1"],D["c1"],F.arb(0))
            tr=ordered(c,"1e-88")
            assert len(tr)==6
            e["t"]=[pair(t,68) for t in tr]
        ans.append(e)
    groups.append({"a":a.mid().str(152,radius=False,more=True),"boxes":ans})
cert={"radius_a":"1e-142","radius_x":"1e-91","radius_t":"1e-54","groups":groups}
Path(__file__).with_name("centers.json").write_text(json.dumps(cert,separators=(",",":"))+"\n")
