#!/usr/bin/env python3
"""Generate decimal centers; gate.py validates them independently."""
import json
from pathlib import Path
import flint as F
from inputs import load_input
F.ctx.prec=930
FWD=load_input("front","fast"); REV=load_input("back","fast")
ra="1e-130"; rx="1e-72"; rt="1e-42"
D=F.acb_poly([F.arb(int(v)) for v in FWD["D"]])
aroots=sorted(D.roots(F.arb("1e-210"),1800),key=lambda z:float(z.real))
def eval_poly(vals,x):
    r=F.arb(0)
    for c in vals[::-1]: r=r*x+F.arb(str(c))
    return r
def compair(z,n):
    im="0" if z.imag.contains(0) else z.imag.mid().str(n,radius=False,more=True)
    return [z.real.mid().str(n,radius=False,more=True),im]
def constraints(a,data):
    R=data["out"]
    coeff=[eval_poly([p[j] if j<len(p) else 0 for p in R],a)
           for j in range(max(map(len,R)))]
    S=F.acb_poly(coeff)
    rr=S.roots(F.arb("1e-110"),1800)
    ans=[]
    fi=[eval_poly(data["D"][i+1:],a) for i in range(6)]
    for xx in sorted(rr,key=lambda z:(float(z.real),float(z.imag))):
        entry={"x":compair(xx,88)}
        if xx.imag.contains(0):
            X=xx.real
            f1=F.acb_poly([fi[i]*eval_poly(data["B1"][i],X) for i in range(6)])
            tr=f1.roots(F.arb("1e-66"),1800)
            entry["t"]=[compair(t,58) for t in sorted(tr,key=lambda z:(float(z.real),float(z.imag)))]
        ans.append(entry)
    return ans
cert={"radius_a":ra,"radius_x":rx,"radius_t":rt,"groups":[]}
for j,aa in enumerate(aroots,1):
    assert aa.imag.contains(0)
    a=aa.real
    print("centers embedding",j,flush=True)
    cert["groups"].append({"a":a.mid().str(137,radius=False,more=True),
                          "front":constraints(a,FWD),"inverse":constraints(1-a,REV)})
Path(__file__).with_name("centers.json").write_text(json.dumps(cert,separators=(",",":"))+"\n")
