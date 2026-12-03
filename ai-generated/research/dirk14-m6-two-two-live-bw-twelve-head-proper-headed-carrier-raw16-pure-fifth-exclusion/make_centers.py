#!/usr/bin/env python3
"""High-precision center proposer only; each result is independently certified."""
import mpmath as m
import json
from pathlib import Path
from pure_form import D,at,divlin,constant_data,unmarked,marked,fifth
m.mp.dps=213
def rr(p):
    return sorted(m.polyroots(p[::-1],maxsteps=8500,extraprec=600),
                  key=lambda z:(m.re(z),m.im(z)))
def real(z):return abs(m.im(z))<m.mpf("1e-167")
def box(z):
    return [m.nstr(m.re(z),185),("0" if real(z) else m.nstr(m.im(z),185))]
r={"a":"1e-155","x":"1e-155","t":"1e-67","u":"1e-50","w":"1e-34"}
as_=rr(list(map(m.mpf,D)))
xs=rr(list(map(m.mpf,(-5,6,-4,1))))
x=[m.re(z) for z in xs if real(z)][0]
dat=constant_data(x,m.mpf,bool)
payload={"r":r,"x":[box(z) for z in xs],"groups":[]}
for a in as_:
    F=divlin(list(map(m.mpf,D)),a)
    A,B,R=unmarked(F,x,dat,bool)
    out={"a":box(a),"t":[],"marked":[]}
    def for_u(u,admitted):
        r={"box":box(u)}
        if admitted:
            VU,c,J5,g=fifth(x,m.re(u),dat,m.mpf,bool)
            r["w"]=[box(w) for w in rr(g)]
        return r
    for t in rr(R):
        q={"box":box(t)}
        if real(t):
            t=m.re(t)
            Aq=[at(v,t) for v in A];Bq=[at(v,t) for v in B]
            q["u"]=[for_u(u,real(u) and abs(at(Bq,m.re(u)))<m.mpf('1e-155')*max(1,*[abs(v) for v in Bq]))
                    for u in rr(Aq)]
        out["t"].append(q)
    for which in (0,1,2):
        q=marked(F,a,x,dat,which,m.mpf)
        out["marked"].append([for_u(u,real(u)) for u in rr(q)])
    payload["groups"].append(out)
    print("Proposed",m.nstr(a,9),flush=True)
Path(__file__).with_name("centers.json").write_text(json.dumps(payload,indent=2)+"\n")
