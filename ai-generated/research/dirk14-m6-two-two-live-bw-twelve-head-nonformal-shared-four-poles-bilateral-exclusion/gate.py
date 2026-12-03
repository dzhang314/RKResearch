#!/usr/bin/env python3
"""Matched-embedding real pole separation with directed or exact rational root inclusions."""
from fractions import Fraction as F
from math import comb
import json
from pathlib import Path
import sys
from inputs import load
from rational_intervals import I,at as exact_at,center as exact_center,certify_roots

assert sys.argv[1:] in (["fast"],["direct"])
mode=sys.argv[1]; direct=mode=="direct"
D=load(mode)
P=D["D"]
assert len(P)==7 and P[-1]==429
assert [(-1)**k*sum(P[j]*comb(j,k) for j in range(k,len(P)))
        for k in range(len(P))]==list(P)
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
        p=L.acb_poly(coeff)
        assert p.degree()+1==len(coeff) and nonzero(coeff[-1])
        actual=p.roots(L.arb(rad)/100,1800)
        assert len(actual)==len(boxes)==p.degree()
        r=val(rad)
        matched=[0]*len(boxes)
        for z in actual:
            where=[j for j,(a,b) in enumerate(boxes) if abs(z-L.acb(L.arb(a),L.arb(b)))<r]
            assert len(where)==1,(len(where),z)
            matched[where[0]]+=1
        assert matched==[1]*len(boxes)
        r0=F(rad)
        for j,(a,b) in enumerate(boxes):
            a,b=F(a),F(b)
            assert b==0 or abs(b)>r0
            for u,v in boxes[:j]:
                assert (a-F(u))**2+(b-F(v))**2>4*r0*r0

def coeffs_at_a(data,a):
    rs=data["out"]
    return [at([b[j] if j<len(b) else 0 for b in rs],a) for j in range(max(map(len,rs)))]

def candidates(a,boxes):
    p=coeffs_at_a(D,a)
    assert len(p)==61
    roots(p,[v["x"] for v in boxes],rx)
    fi=[at(P[j+1:],a) for j in range(6)]
    out=[]
    for box in boxes:
        ex,ei=box["x"]
        if F(ei): continue
        x=center(ex,rx)
        F1=[fi[j]*at(D["B1"][j],x) for j in range(6)]
        F2=[fi[j]*at(D["B2"][j],x) for j in range(6)]
        roots(F1,box["t"],rt)
        choices=[]
        for a0,b0 in box["t"]:
            if F(b0): continue
            t=center(a0,rt)
            if not nonzero(at(F2,t)):
                choices.append(t)
        assert len(choices)==1
        t=choices[0]
        den=1-2*x
        assert nonzero(t) and nonzero(x-1) and nonzero(den)
        r=x**3*(x-2)/den
        ft=at(fi,t)
        assert nonzero(r) and nonzero(ft)
        hx=at(fi,t*x)/(r*ft)
        assert nonzero(1-hx)
        out.append(t*(x-hx)/(1-hx))
    return out

groups=C["groups"]
assert len(groups)==6
intervals=[]
for group in groups:
    a=F(group["a"]); d0=F(ra)
    l,r=a-d0,a+d0
    assert 0<l<r<1 and (not intervals or intervals[-1][1]<l)
    assert exact_at(P,l)*exact_at(P,r)<0
    intervals.append((l,r))
sets=[candidates(center(g["a"],ra),g["boxes"]) for g in groups]
assert [len(s) for s in sets]==[26,26,30,22,26,30]
bound=F(1,2000) if direct else val(F(1,2000))
for i,left in enumerate(sets):
    right=[1-b for b in sets[-i-1]]
    assert all(sep(a,b)>bound for a in left for b in right)
    print(f"Embedding {i+1}: {len(left)} forward and {len(right)} reflected inverse necessary real pole intervals; every pair separated by >1/2000.",flush=True)
print("All six original fixed roots covered in both orientation families; the actual shared proper nonformal clock is impossible.")
