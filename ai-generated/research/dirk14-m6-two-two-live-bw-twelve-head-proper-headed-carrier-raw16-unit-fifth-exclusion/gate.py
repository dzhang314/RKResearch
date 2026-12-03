#!/usr/bin/env python3
"""Independently complete all real fifth comparisons using Arb or rational Rouché."""
from os import environ,pathsep
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
import json,sys
from polyform import D,divlin,fifth,scale_poly
direct=sys.argv[1]=="direct"
here=Path(__file__).resolve().parent
root_name="dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-four-poles-bilateral-exclusion"
pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
roots=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
parent=next(r/root_name for r in roots if (r/root_name/"SHA256SUMS").is_file() and
       sha256((r/root_name/"SHA256SUMS").read_bytes()).hexdigest()==pins[root_name])
sys.path.insert(0,str(parent))
from rational_intervals import I,at as exact_at,center as exact_center,certify_roots
sys.path.pop(0)
if direct:
    val,at,center,cover=I,exact_at,exact_center,certify_roots
    def nonzero(a):return not a.zero()
else:
    import flint as L
    L.ctx.prec=930
    def val(a):return L.arb(str(a))
    def center(a,r):return L.arb(a)+L.arb("0 +/- "+r)
    def at(p,z):
        v=L.arb(0)
        for c in p[::-1]:v=v*z+(c if isinstance(c,L.arb) else val(c))
        return v
    def nonzero(a):return not a.contains(0)
    def cover(coeff,boxes,rad):
        p=L.acb_poly(coeff)
        assert p.degree()+1==len(coeff) and nonzero(coeff[-1])
        c=p.roots(val(rad)/100,1800)
        assert len(c)==len(boxes)==p.degree()
        hit=[0]*len(boxes)
        for z in c:
            test=[j for j,(a,b) in enumerate(boxes) if abs(z-L.acb(L.arb(a),L.arb(b)))<val(rad)]
            assert len(test)==1
            hit[test[0]]+=1
        assert hit==[1]*len(boxes)
        rad=Q(rad)
        for j,(a,b) in enumerate(boxes):
            a,b=Q(a),Q(b)
            assert b==0 or abs(b)>rad
            for u,v in boxes[:j]:assert (a-Q(u))**2+(b-Q(v))**2>4*rad*rad
def real_box(box,r):
    a,b=box
    return None if Q(b) else center(a,r)

C=json.loads((here/"centers.json").read_text())
r=C["r"]
cover(list(map(val,D)),C["a"],r["a"])
As=[real_box(a,r["a"]) for a in C["a"]]
assert all(a is not None for a in As) and len(As)==6
assert all(Q(r["a"])<Q(a[0])<1-Q(r["a"]) for a in C["a"])
Fs=[divlin(list(map(val,D)),a) for a in As]
cover(list(map(val,(3,-7,3))),[x["box"] for x in C["x"]],r["x"])
tot,unmarked_scales,marked_scales,marked_fifth,regular_fifth=[0]*5
for xx in C["x"]:
    x=real_box(xx["box"],r["x"])
    assert x is not None
    cover([405*x-180,-385*x,30*x+155],[d["box"] for d in xx["u"]],r["u"])
    for uu in xx["u"]:
        u=real_box(uu["box"],r["u"])
        assert u is not None
        y,V,W,chi2,J3,J5,p=fifth(val,x,u,nonzero)
        cover(p,uu["w"],r["w"])
        ws=[z for v in uu["w"] if (z:=real_box(v,r["w"])) is not None]
        assert len(ws) in (1,3)
        zz,VV=[val(1),y,u],[val(1),V,W]
        assert len(uu["t"])==len(Fs)
        cur=[0]*4
        for a,F,tt in zip(As,Fs,uu["t"]):
            c=scale_poly(F,y,u,V,W)
            assert len(c)==6 and nonzero(c[-1])
            cover(c,tt,r["t"])
            unmarked=[(None,t) for z in tt if (t:=real_box(z,r["t"])) is not None]
            marked=[(m,a/z) for m,z in enumerate(zz)]
            cur[0]+=len(unmarked);cur[1]+=len(marked)
            for m,t in unmarked+marked:
                assert nonzero(t)
                if m is None:
                    assert nonzero(at(p,a/t)),(xx["box"],uu["box"],"fifth marked")
                    cur[2]+=1
                i,j=[k for k in range(3) if k!=m][:2]
                zi,zj=zz[i],zz[j]
                Hi,Hj=at(F,t*zi)/VV[i],at(F,t*zj)/VV[j]
                for w in ws:
                    H=Hi*(zj-w)+Hj*(w-zi)
                    res=at(J5,w)*H-at(J3,val(1))*at(chi2,w)*at(F,t*w)*(zj-zi)
                    assert nonzero(res),(xx["box"],uu["box"],m,"regular fifth")
                    cur[3]+=1
        a,b,c,d=cur
        print(f"Quadratic case {tot+1}: {len(ws)} real fifth roots; {a} unmarked and {b} marked scales; {c} marked-fifth and {d} ordinary-fifth tests excluded.")
        tot+=1;unmarked_scales+=a;marked_scales+=b;marked_fifth+=c;regular_fifth+=d
assert tot==4 and marked_scales==72 and marked_fifth==unmarked_scales and marked_fifth+regular_fifth==600
print(f"All {tot} quadratic cases, {unmarked_scales} unmarked and {marked_scales} marked scales covered; {marked_fifth} marked and {regular_fifth} regular fifth tests all fail.")
