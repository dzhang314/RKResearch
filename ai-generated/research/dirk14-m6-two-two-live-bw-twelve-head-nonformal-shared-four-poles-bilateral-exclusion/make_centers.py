#!/usr/bin/env python3
"""Propose root-disk centers for the bilateral certificate; the verifier never trusts them."""
from pathlib import Path
import json
import flint as F
from inputs import load

F.ctx.prec=930
data=load("fast")
def at(vals,x):
    r=F.arb(0)
    for c in vals[::-1]:
        r=r*x+F.arb(str(c))
    return r
def centers(z,n):
    im="0" if z.imag.contains(0) else z.imag.mid().str(n,radius=False,more=True)
    return [z.real.mid().str(n,radius=False,more=True),im]
def ordered(p,tol):
    return sorted(p.roots(F.arb(tol),1800),key=lambda z:(float(z.real),float(z.imag)))
aroots=ordered(F.acb_poly(list(data["D"])),"1e-210")
R=data["out"]; groups=[]
for a in aroots:
    assert a.imag.contains(0)
    a=a.real
    rs=[at([p[j] if j<len(p) else 0 for p in R],a) for j in range(max(map(len,R)))]
    fi=[at(data["D"][j+1:],a) for j in range(6)]
    ans=[]
    for z in ordered(F.acb_poly(rs),"1e-110"):
        row={"x":centers(z,88)}
        if z.imag.contains(0):
            c=[fi[j]*at(data["B1"][j],z.real) for j in range(6)]
            row["t"]=[centers(v,58) for v in ordered(F.acb_poly(c),"1e-66")]
        ans.append(row)
    groups.append({"a":a.mid().str(137,radius=False,more=True),"boxes":ans})
cert={"radius_a":"1e-130","radius_x":"1e-72","radius_t":"1e-42","groups":groups}
Path(__file__).with_name("centers.generated.json").write_text(json.dumps(cert,separators=(",",":"))+"\n")
