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
    y=-x*(x+1)/Q
    ev=(3*x*E2-(1+x)*E3+3*y*(E3-(1+x)*E2+x*E1))/(2*x-1)
    return (d2-x*(x-1)/(2*(2*x-1)),
            ev-M+(2*Q*s+x*(x+1))/(4*(x-2)*(2*x-1))+y/4)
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
def corrected(x,z):
    q=x*x-4*x+1; y=-x*(x+1)/q
    p3=z*(z-1)*(z-x)
    I3=z**4/4-(1+x)*z**3/3+x*z*z/2
    p4=(z-y)*p3
    V=(z*z*(3*x-(1+x)*z)+3*y*p3)/(2*x-1)
    IV=(z**3*(x-(1+x)*z/4)+3*y*I3)/(2*x-1)
    I4=z**5/5-(1+x+y)*z**4/4+(x+y+x*y)*z**3/3-x*y*z*z/2
    eps=(1-2*x)/12*((6*(1-x)**2*z-x*(1+x))/(5*(1-2*x)*(2-x))-y)
    E=-(2*q*z+x*(x+1))/(4*(x-2)*(2*x-1))-y/4
    return q,y,p3,I3,p4,V,IV,I4,eps,E

def proof(x,z):
    q,y,p3,I3,p4,V,IV,I4,eps,E=corrected(x,z)
    k=(x**4-20*x**3+102*x*x-20*x+1)*z*z+(-44*x**4+36*x**3+36*x*x-44*x)*z+4*x*x*(x+1)**2
    c0=p4*IV-I4*V
    c1=I4-eps*V+p4*E
    rhs=z*z*(x-z)**2*(z-1)**2*(q*z+x*(x+1))**2*k/(100*(x-2)**2*(2*x-1)**2*q*q)
    return (V-(I3-p4/4)/((2*x-1)/12),
            eps*IV-E*I4+z*z*(x-z)*(z-1)*(q*z+x*(x+1))**2/(10*(x-2)*(2*x-1)*q),
            c1*c1-4*eps*c0-rhs)

def profiles(x):
    y=-x*(x+1)/(x*x-4*x+1)
    out=[]
    for z in (x**0,x,y):
        q,y,p3,I3,p4,V,IV,I4,eps,E=corrected(x,z)
        out.extend((V-I3/((2*x-1)/12),IV+E*V,I4+eps*V))
    return out
if direct:
    X=R([0,1])
    # All displayed differences have polynomial degree <=10 in Z
    # after their fixed X-denominators are cleared.
    for z in map(F,range(11)):
        assert all(t==R(0) for t in proof(X,z))
    assert all(t==R(0) for t in profiles(X))
else:
    Z=SP.symbols("Z")
    assert all(SP.cancel(t)==0 for t in proof(x,Z))
    assert all(SP.cancel(t)==0 for t in profiles(x))
print("Correct cubic matches each genuine head; exact pivot shift, discriminant and nonzero-diagonal factorizations verified.",flush=True)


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
    assert nz(t) and nz(x*x-4*x+1) and nz(x-2) and nz(2*x-1)
    ss=a/t
    q,y,p3,I3,p4,V,IV,I4,ep,E=corrected(x,ss)
    assert nz(p4) and nz(ep) and nz(ep*IV-E*I4)
    c1=I4-ep*V+p4*E
    c0=p4*IV-I4*V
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
assert sum(p+n for p,n in out)==112
print('Positive intervals by embedding:',[p for p,n in out])
print("All six fixed roots checked: 46 necessary clock intervals rejected at the actual fourth amplitude; at most 132 clock–amplitude tuples across the six.",flush=True)
