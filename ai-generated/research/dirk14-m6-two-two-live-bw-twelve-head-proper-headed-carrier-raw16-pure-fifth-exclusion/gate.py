#!/usr/bin/env python3
"""Full pure-interposed real cover; no approximate result is trusted."""
from os import environ,pathsep
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
import json,sys
from pure_form import D,divlin,constant_data,unmarked,marked,fifth,strict_read
direct=sys.argv[1]=="direct"
here=Path(__file__).resolve().parent
name="dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-four-poles-bilateral-exclusion"
pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
roots=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
source=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
       sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==pins[name])
sys.path.insert(0,str(source))
from rational_intervals import I,at as exact_at,center as exact_center,certify_roots
sys.path.pop(0)

if direct:
    val,at,center,cover=I,exact_at,exact_center,certify_roots
    def nonzero(a):return not a.zero()
else:
    import flint as L
    L.ctx.prec=1500
    def val(a):return L.arb(str(a))
    def center(a,r):return L.arb(a)+L.arb("0 +/- "+r)
    def at(p,z):
        v=L.arb(0)
        for a in p[::-1]:v=v*z+(a if isinstance(a,L.arb) else val(a))
        return v
    def nonzero(a):return not a.contains(0)
    def cover(coeff,boxes,rad):
        p=L.acb_poly(coeff)
        assert p.degree()+1==len(coeff) and nonzero(coeff[-1])
        arr=p.roots(val(rad)/100,3000)
        assert len(arr)==len(boxes)==p.degree()
        count=[0]*len(boxes)
        for z in arr:
            hits=[i for i,(a,b) in enumerate(boxes) if abs(z-L.acb(L.arb(a),L.arb(b)))<val(rad)]
            assert len(hits)==1, (len(hits),z)
            count[hits[0]]+=1
        assert count==[1]*len(boxes)
        rho=Q(rad)
        for i,(a,b) in enumerate(boxes):
            a,b=Q(a),Q(b)
            assert b==0 or abs(b)>rho
            for u,v in boxes[:i]:assert (a-Q(u))**2+(b-Q(v))**2>4*rho*rho

def real_box(d,r):
    a,b=d
    return None if Q(b) else center(a,r)
def certified(p,boxes,r,n):
    assert len(p)==n+1 and nonzero(p[-1]) and len(boxes)==n
    cover(p,boxes,r)

C=json.loads((here/"centers.json").read_text())
r=C["r"]
certified(list(map(val,(-5,6,-4,1))),C["x"],r["x"],3)
X=[z for b in C["x"] if (z:=real_box(b,r["x"])) is not None]
assert len(X)==1
x=X[0]; dat=constant_data(x,val,nonzero)
certified(list(map(val,D)),[j["a"] for j in C["groups"]],r["a"],6)
marked_counts=[0,0,0]
count_t,marked_fifth,regular_fifth=[0]*3
def run_candidate(F,a,x,t,u,which,wdata):
    assert nonzero(t) and nonzero(at(F,t*x))
    VU,chi2,J5,fifth_p=fifth(x,u,dat,val,nonzero)
    assert nonzero(fifth_p[-1]) # exact leading-drop candidate absent from this admitted locus
    certified(fifth_p,wdata,r["w"],3)
    m=0
    if which is None:
        assert nonzero(at(fifth_p,a/t)),"marked fifth comparison"
        m=1
    n=0
    for w in wdata:
        w=real_box(w,r["w"])
        if w is None:continue
        assert nonzero(strict_read(F,t,a,x,u,w,VU,chi2,J5,dat,which)),"regular fifth comparison"
        n+=1
    return m,n

for ii,g in enumerate(C["groups"]):
    aa=g["a"]
    a=real_box(aa,r["a"])
    assert a is not None and Q(r["a"])<Q(aa[0])<1-Q(r["a"])
    F=divlin(list(map(val,D)),a)
    A,B,T=unmarked(F,x,dat,nonzero)
    certified(T,[d["box"] for d in g["t"]],r["t"],20)
    q=0;mc=[0]*3;cr=0;cm=0
    for d in g["t"]:
        t=real_box(d["box"],r["t"])
        if t is None:
            assert "u" not in d
            continue
        assert nonzero(t)
        q+=1
        aa=[at(p,t) for p in A]
        bb=[at(p,t) for p in B]
        certified(aa,[d2["box"] for d2 in d["u"]],r["u"],2)
        survivors=[]
        for d2 in d["u"]:
            u=real_box(d2["box"],r["u"])
            if u is None or nonzero(at(bb,u)):
                assert "w" not in d2
                continue
            assert "w" in d2
            survivors.append(d2)
            y1,y2=run_candidate(F,a,x,t,u,None,d2["w"])
            cm+=y1;cr+=y2
        assert len(survivors)==1
    y=dat[0]
    for which,paths in enumerate(g["marked"]):
        z=marked(F,a,x,dat,which,val)
        certified(z,[p["box"] for p in paths],r["u"],(3,3,7)[which])
        for d in paths:
            u=real_box(d["box"],r["u"])
            if u is None:
                assert "w" not in d
                continue
            t=a/[val(1),y,u][which]
            m,n=run_candidate(F,a,x,t,u,which,d["w"])
            assert m==0
            cr+=n
            mc[which]+=1
    print(f"Embedding {ii+1}: {q} unmarked pairs, marked cases {mc}; excluded {cm} marked and {cr} regular fifth reads.")
    count_t+=q;marked_fifth+=cm;regular_fifth+=cr
    for i,v in enumerate(mc):marked_counts[i]+=v
assert (count_t,marked_counts,marked_fifth,regular_fifth)==(58,[6,14,42],58,298)
print('All true pure-interposition fifth cases excluded: 58 marked and 298 regular exact comparisons.')
