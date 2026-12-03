#!/usr/bin/env python3
"""Actual marked-fit algebra and two validated real scale/discriminant covers."""
from fractions import Fraction as F
import sys,json
from pathlib import Path
from direct_rf import R
from inputs import load,residual,scales
from rational_intervals import I,at as exact_at,center as exact_center,certify_roots
assert sys.argv[1:] in (["fast"],["direct"])
mode=sys.argv[1]; direct=mode=="direct"
D=load(mode)
def identity(x,A,s):
    E1=-A/(6*(A-1)); E2=-1/(6*(A-1)); E3=(A-3)/(12*(A-1))
    Q=x*x-4*x+1; Rx=x**3*(x-2)/(1-2*x)
    d1=F(1,2)+E1
    d2=(x**3/3+E2*Rx-x*x/2-E1*Rx)/(x*(x-1))
    g1=x*x/2+E1*Rx-d2*x
    M=d1+(s-1)*(d2+g1/Rx-d1)/(x-1)
    ev=(3*x*E2-(1+x)*E3)/(2*x-1)
    return (d2-x*(x-1)/(2*(2*x-1)),
            ev-M+(2*Q*s+x*(x+1))/(4*(x-2)*(2*x-1)))
if direct:
    # After multiplying by A-1 the two differences have A-degree <=1,
    # and S-degree <=1. Evaluate an exact 2x2 rational-function coefficient grid.
    for A in map(F,(2,3)):
        for s in map(F,(0,1)):
            assert identity(R([0,1]),A,s)==(R(0),R(0))
else:
    import sympy as SP
    x,A,s=SP.symbols('x A s')
    assert all(SP.cancel(t)==0 for t in identity(x,A,s))
print("Exact second diagonal and pivot-independent marked quadratic coefficient verified.",flush=True)

C=json.loads(Path(__file__).with_name("centers.json").read_text())
ra,rx,rt=[C[k] for k in ("radius_a","radius_x","radius_t")]
if direct:
    center=exact_center; at=exact_at
    def val(v):return I(v)
    def nz(v):return not v.zero()
    def sign(v):return 1 if v.a>0 else -1 if v.b<0 else 0
    roots=certify_roots
else:
    import flint as L
    L.ctx.prec=960
    def val(v):return L.arb(str(v))
    def center(a,r):return L.arb(a)+L.arb("0 +/- "+r)
    def at(vals,x):
        r=L.arb(0)
        for v in vals[::-1]:r=r*x+(v if isinstance(v,L.arb) else val(v))
        return r
    def nz(v):return not v.contains(0)
    def sign(v):return 1 if v>0 else -1 if v<0 else 0
    def roots(coeff,boxes,rad):
        p=L.acb_poly(coeff)
        assert p.degree()+1==len(coeff) and nz(coeff[-1])
        actual=p.roots(L.arb(rad)/100,2200)
        assert len(actual)==len(boxes)==p.degree()
        rr=val(rad)
        matched=[0]*len(boxes)
        for z in actual:
            where=[j for j,(a,b) in enumerate(boxes) if abs(z-L.acb(L.arb(a),L.arb(b)))<rr]
            assert len(where)==1
            matched[where[0]]+=1
        assert matched==[1]*len(boxes)
        r0=F(rad)
        for j,(a,b) in enumerate(boxes):
            a,b=F(a),F(b)
            assert b==0 or abs(b)>r0
            for u,v in boxes[:j]:
                assert (a-F(u))**2+(b-F(v))**2>4*r0*r0

def test(a,x,t):
    q=x*x-4*x+1
    assert nz(t) and nz(q) and nz(x-2) and nz(2*x-1)
    y=-x*(x+1)/q; s=a/t
    p4=s*(s-1)*(s-x)*(s-y)
    assert nz(p4)
    I4=s**5/5-(1+x+y)*s**4/4+(x+y+x*y)*s**3/3-x*y*s**2/2
    V=s**2*(3*x-(1+x)*s)/(2*x-1)
    Iv=s**3*(x-(1+x)*s/4)/(2*x-1)
    E=-(2*q*s+x*(x+1))/(4*(x-2)*(2*x-1))
    phi=(6*(1-x)**2*s-x*(1+x))/(5*(1-2*x)*(2-x))
    ep=(1-2*x)*(phi-y)/12
    assert nz(ep) and nz(ep*Iv-E*I4)
    c1=I4-ep*V+p4*E
    c0=p4*Iv-I4*V
    v=sign(c1*c1-4*ep*c0)
    assert v in (-1,1)
    return v

groups=C["groups"]; assert len(groups)==6
A=[]; out=[]
for group in groups:
    a=F(group["a"]); r0=F(ra)
    l,r=a-r0,a+r0
    assert 0<l<r<1 and (not A or A[-1][1]<l)
    assert exact_at(D["D"],l)*exact_at(D["D"],r)<0
    A.append((l,r))
    a=center(group["a"],ra)
    p=residual(D,a,at)
    assert len(p)==39
    boxes=group["boxes"]
    roots(p,[v["x"] for v in boxes],rx)
    vote=[]
    for box in boxes:
        ex,xi=box["x"]
        if F(xi):continue
        x=center(ex,rx)
        F1=scales(D,a,x,at,D["b1"],D["c1"],val(0))
        F2=scales(D,a,x,at,D["b2"],D["c2"],val(0))
        assert len(F1)==7
        roots(F1,box["t"],rt)
        choices=[]
        for ts,ti in box["t"]:
            if F(ti):continue
            t=center(ts,rt)
            if not nz(at(F2,t)):
                choices.append(t)
        assert len(choices)==1
        vote.append(test(a,x,choices[0]))
    pos=vote.count(1);neg=vote.count(-1)
    out.append((pos,neg))
    print(f"Embedding {len(out)}: {pos+neg} necessary real clock pairs, {pos} positive and {neg} negative quadratic discriminants; zero diagonal excluded throughout.",flush=True)
assert out==[(18,2),(10,10),(14,12),(8,6),(10,6),(12,4)]
print("All six fixed roots checked: 40 necessary clock intervals rejected at the actual fourth amplitude; at most 144 clock–amplitude tuples across the six.",flush=True)
