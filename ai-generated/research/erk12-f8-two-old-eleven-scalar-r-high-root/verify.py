"""Outward root in the actual three-variable quadratic/monic-cubic system."""
from pathlib import Path
from math import prod
import json
from flint import arb
from real3 import D, dQ, aQ, rq
from lift3 import mesh,structure,ar

v=json.loads(Path(__file__).with_name("root3.json").read_text())
pp=v["p"]; p=aQ(*pp)
iv=[tuple(aQ(v)for v in row)for row in v["inverse"]]
center=v["center"]
pivot=tuple(v["pivot"])
rad=rq(1,10**85)
raw=[arb(rq(t),rad)for t in center]

def E(X,Q):
    G,C=mesh(Q(*pp),*X,Q,pivot,True)
    return [C["eqT"],*G]
F=E([D(a,tuple(arb(int(j==i))for j in range(3)))for i,a in enumerate(raw)],dQ)
C=E([D(aQ(a))for a in center],dQ)
yy=[[sum(a*b.d[j]for a,b in zip(row,F))for j in range(3)]for row in iv]
assert all(sum(abs(v-int(i==j))for j,v in enumerate(row))<aQ("1e-42")for i,row in enumerate(yy))
assert all(abs(sum(a*b.x for a,b in zip(row,C)))<aQ("1e-121")for row in iv)
print("exact movable r/highest joint root at rational p=-3/20: radius 1e-85, center <1e-121 and contraction <1e-42")
f,dat=mesh(p,*raw,aQ,pivot,True)
assert all(0 not in u for u in (dat["piv"],dat["v_t"],dat["eta"],*dat["dp"]))
assert all(0 in v for v in dat["hr"])
mul,pi,nd,ev,ip,J,_=ar(aQ)
o,z=aQ(1),aQ(0)
u,t,r=raw
s=aQ(1,2)
def br(a,b):
    lo,hi=aQ(a),aQ(b)
    x,y=ev(dat["q3"],lo),ev(dat["q3"],hi)
    assert (x>0>y)or(y>0>x)
    return arb((rq(a)+rq(b))/2,(rq(b)-rq(a))/2)
free=[br(*a)for a in v["brackets"]]
yf=dat["Y"]+free
ordered=[p*u,p*t,p,p*s,p/4,z,r,*free,o]
assert all(a+aQ(".0129")<b for a,b in zip(ordered,ordered[1:]))
gys=[];ms=[]
for j,x in enumerate(yf):
    w=nd(y for i,y in enumerate(yf)if i!=j)
    gys.append(J(w));ms.append(gys[-1]/ev(w,x))
assert all(aQ(".0105")<abs(w)<aQ("3.961")for w in ms)
assert any(w>0 for w in ms) and any(w<0 for w in ms)
v0,v1=-gys[0]/(24*(1-p)),gys[1]/(96*(1-p*s))
assert 0 not in v0-v1
zeta=(v0*s-v1)/(v0-v1)
xi=p*zeta
assert all(abs(xi-y)>aQ(".004")for y in yf)
zD,E,S,source,jq,ve=structure(p,u,aQ)
cubic0=[ev(q,t)for q in jq]
C0=list(E)
assert 0 not in C0[2]
E3=lambda y:prod(y-q for q in (o,s,u))
assert 0 not in E3(t)
beta=dat["eta"]/E3(t)
tau=o/p
Gscale=(v0-v1)/(o-s)
A1=Gscale*E3(tau)*((zeta-t)*beta-(tau-zeta))
AZ=Gscale*E3(zeta)*(zeta-t)*beta
assert aQ("4.85e-6")<A1<aQ("4.87e-6")
assert aQ("5.32e-9")<AZ<aQ("5.35e-9")
zp=ev(source[0],t)
aR=dat["co"][0]*prod(r-v for v in yf[:4])/(gys[4]*zp)
assert aQ(".7469")<aR<aQ(".7471")
print("all eleven exact real masses |b|>.0105 ; true clock gap >.0129 and common root off every physical label")
print("true highest shape rank one with both evaluation coefficients live; actual shared r←t lies (.7469,.7471)")
