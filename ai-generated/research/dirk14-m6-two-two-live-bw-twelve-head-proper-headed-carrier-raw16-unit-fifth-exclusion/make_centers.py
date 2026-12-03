#!/usr/bin/env python3
"""Propose centers only (not part of the two exact replays)."""
import json
import mpmath as m
from pathlib import Path
from polyform import D,divlin,fifth,scale_poly
m.mp.dps=175
def roots(p):
    return sorted(m.polyroots(p[::-1],maxsteps=7000,extraprec=350),
                  key=lambda z:(m.re(z),m.im(z)))
def box(z):
    return [m.nstr(m.re(z),150),m.nstr(m.im(z),150) if abs(m.im(z))>m.mpf('1e-145') else '0']
rr={
    "a": "1e-88",
    "x": "1e-88",
    "u": "1e-77",
    "w": "1e-61",
    "t": "1e-61",
}
As=roots(list(map(m.mpf,D)))
X=roots(list(map(m.mpf,[3,-7,3])))
data={"r":rr,"a":[box(a) for a in As],"x":[]}
for x in X:
    xx={"box":box(x),"u":[]}
    for u in roots([405*x-180,-385*x,30*x+155]):
        y,V,W,chi2,J3,J5,cubic=fifth(m.mpf,x,u,bool)
        www=roots(cubic)
        times=[roots(scale_poly(divlin(D,a),y,u,V,W)) for a in As]
        xx["u"].append({"box":box(u),"w":[box(w) for w in www],
                        "t":[[box(t) for t in group] for group in times]})
    data["x"].append(xx)
Path(__file__).with_name("centers.json").write_text(json.dumps(data,indent=2)+"\n")
