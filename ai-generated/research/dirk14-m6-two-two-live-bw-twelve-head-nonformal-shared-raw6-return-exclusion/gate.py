#!/usr/bin/env python3
"""Directed real and independent rational disk comparison for the raw6 chart."""
from fractions import Fraction as F
import json
from pathlib import Path
import sys
from inputs import load_input
from rational_intervals import I,at as exact_at,center as exact_center,certify_roots
assert sys.argv[1:] in ([],["fast"],["direct"])
direct = sys.argv[1:]==["direct"]
mode="direct" if direct else "fast"
FR=load_input("front",mode); RE=load_input("back",mode)
assert FR["D"]==RE["D"]
C=json.loads(Path(__file__).with_name("centers.json").read_text())
ra,rx,rt=[C[k] for k in ("radius_a","radius_x","radius_t")]
if direct:
    at=exact_at; center=exact_center
    def val(a): return I(a)
    def nonzero(a): return not a.zero()
    def sep(l,r): return max(r.a-l.b,l.a-r.b)
    def roots(coeff,boxes,rad): certify_roots(coeff,boxes,rad)
else:
    import flint as L
    L.ctx.prec=930
    def val(a): return L.arb(str(a))
    def center(a,r): return L.arb(a)+L.arb("0 +/- "+r)
    def at(vals,x):
        v=L.arb(0)
        for c in vals[::-1]:v=v*x+(c if isinstance(c,L.arb) else val(c))
        return v
    def nonzero(a): return not a.contains(0)
    def sep(l,r): return (l-r).abs_lower()
    def roots(coeff,boxes,rad):
        P=L.acb_poly(coeff)
        assert P.degree()+1==len(coeff) and nonzero(coeff[-1])
        actual=P.roots(L.arb(rad)/100,1800)
        assert len(actual)==len(boxes)==P.degree()
        r=val(rad)
        matched=[0]*len(boxes)
        for z in actual:
            where=[]
            for i,(a,b) in enumerate(boxes):
                cc=L.acb(L.arb(a),L.arb(b))
                if abs(z-cc)<r: where.append(i)
            assert len(where)==1,(len(where),z)
            matched[where[0]]+=1
        assert matched==[1]*len(boxes)
        r0=F(rad)
        for i,(a,b) in enumerate(boxes):
            a,b=F(a),F(b)
            assert b==0 or abs(b)>r0
            for u,v in boxes[:i]:
                assert (a-F(u))**2+(b-F(v))**2>4*r0*r0

def poly_at_a(data,a):
    R=data["out"]
    return [at([p[j] if j<len(p) else 0 for p in R],a) for j in range(max(map(len,R)))]

def residual_poles(a,data,boxes,side):
    p=poly_at_a(data,a)
    roots(p,[v["x"] for v in boxes],rx)
    fi=[at(data["D"][i+1:],a) for i in range(6)]
    out=[]
    for box in boxes:
        ex,ei=box["x"]
        if F(ei): continue  # disjoint disk and off the real line
        x=center(ex,rx)
        F1=[fi[i]*at(data["B1"][i],x) for i in range(6)]
        F2=[fi[i]*at(data["B2"][i],x) for i in range(6)]
        roots(F1,box["t"],rt)
        choices=[]
        for a0,b0 in box["t"]:
            if F(b0):continue
            t=center(a0,rt)
            if not nonzero(at(F2,t)):
                choices.append(t)
        assert len(choices)==1
        t=choices[0]
        q=x*x-4*x+1
        assert nonzero(t) and nonzero(q) and nonzero(x-1)
        if side=="front":
            s=-x*(x+1)*(3*x*x-7*x+3)/(2*(x-1)**2*q)
            theta=t*s
        else:
            r=x**3*(x-2)/(1-2*x)
            ft=at(fi,t)
            assert nonzero(r) and nonzero(ft)
            hx=at(fi,t*x)/(r*ft)
            assert nonzero(1-hx)
            theta=1-t*(x-hx)/(1-hx)
        out.append(theta)
    return out

groups=C["groups"]
assert len(groups)==6
A=[]
for group in groups:
    a=F(group["a"]); d0=F(ra)
    l,r=a-d0,a+d0
    assert 0<l<r<1 and (not A or A[-1][1]<l)
    assert exact_at(FR["D"],l)*exact_at(FR["D"],r)<0
    A.append((l,r))
f_expected=[16,12,12,8,8,8]; b_expected=[30,26,22,30,26,26]
for i,group in enumerate(groups):
    a=center(group["a"],ra)
    pf=residual_poles(a,FR,group["front"],"front")
    pb=residual_poles(1-a,RE,group["inverse"],"inverse")
    assert len(pf)==f_expected[i] and len(pb)==b_expected[i]
    bound=F(1,1000) if direct else val(F(1,1000))
    assert all(sep(f,b)>bound for f in pf for b in pb)
    print(f"Embedding {i+1}: {len(pf)} forward and {len(pb)} inverse real pole candidates; every pair separated by >1/1000.",flush=True)
print("All six original fixed roots covered; no common absolute forward theta and reflected inverse pole.")
