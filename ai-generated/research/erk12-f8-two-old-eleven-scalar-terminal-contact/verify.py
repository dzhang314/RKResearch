"""Outward exact literal seven-variable early/high/contact-free root."""
from pathlib import Path
from math import prod
from flint import arb
import json
from real7 import D,dQ,aQ,rq
from lift3 import mesh,ar,structure
from tail import read

v=json.loads(Path(__file__).with_name("late7.json").read_text())
pivot=tuple(v["pivot"]); tr=tuple(v["triple"])
iv=[[aQ(x)for x in row]for row in v["inverse"]]
rad=rq(1,10**88)
box=[arb(rq(x),rad)for x in v["center"]]
def E(X,Q):
    p,u,t,r,*free=X
    rr,d=mesh(p,u,t,r,Q,pivot,True)
    mul,plus,nd,ev,ip,J,_=ar(Q)
    X,sh=read(p,u,t,r,free,Q,pivot,tr)
    return [d["eqT"],*rr,*(ev(d["q3"],a)for a in free),X[0][0]]
FC=E([D(aQ(x))for x in v["center"]],dQ)
FB=E([D(x,tuple(arb(int(j==i))for j in range(7)))for i,x in enumerate(box)],dQ)
CJ=[[sum(a*b.d[k]for a,b in zip(row,FB))for k in range(7)]for row in iv]
assert all(abs(sum(a*b.x for a,b in zip(row,FC)))<aQ("1e-121")for row in iv)
assert all(sum(abs(a-int(i==j))for j,a in enumerate(row))<aQ("1e-35")for i,row in enumerate(CJ))
print("exact original 7D early/high/contact-free root: radius 1e-88, center <1e-121, contraction <1e-35")
p,u,t,r,*free=box
o,z,s=aQ(1),aQ(0),aQ(1,2)
f,dat=mesh(p,u,t,r,aQ,pivot,True)
assert all(0 not in v for v in (dat["piv"],dat["v_t"],dat["eta"],*dat["dp"]))
assert all(0 in v for v in dat["hr"])
mul,pi,nd,ev,ip,J,_=ar(aQ)
yf=dat["Y"]+free
order=[p*u,p*t,p,p*s,p/4,z,r,*free,o]
assert all(a+aQ(".0396")<b for a,b in zip(order,order[1:]))
gys=[];ms=[]
for i,x in enumerate(yf):
    w=nd(v for j,v in enumerate(yf)if i!=j)
    gys.append(J(w)); ms.append(gys[-1]/ev(w,x))
assert all(abs(m)>aQ(".0018")for m in ms)
assert any(w>0 for w in ms) and any(w<0 for w in ms)
v0,v1=-gys[0]/(24*(1-p)),gys[1]/(96*(1-p*s))
zeta=(v0*s-v1)/(v0-v1)
xi=p*zeta
assert all(abs(xi-x)>aQ(".0144")for x in yf)
Zpoly,*_=structure(p,u,aQ)[3]
tau=o/p; E3=lambda y:prod(y-j for j in (o,s,u))
beta=dat["eta"]/E3(t)
Gscale=(v0-v1)/(o-s)
A1=Gscale*E3(tau)*((zeta-t)*beta-(tau-zeta))
AZ=Gscale*E3(zeta)*(zeta-t)*beta
assert all(0 not in v for v in (A1,AZ,E3(t)))
aR=dat["co"][0]*prod(r-v for v in yf[:4])/(gys[4]*ev(Zpoly,t))
assert 0 not in aR
ds,cloud=read(p,u,t,r,free,aQ,pivot,tr)
assert all(0 not in w for w in cloud["mix"][5:])
assert all(0 in v for v in (ds[0][0],AZ/A1-cloud["ratio"]))
assert abs(cloud["mix"][tr[2]])>aQ("1.69e-6")
print("same strict actual rough-p rank profile, eleven live mixed masses and true gaps >.0396")
i,j,l=tr
X=[o-y for y in cloud["mesh"]]
q=[w-cloud["mix"][j]/cloud["mix"][l]*v for w,v in zip(cloud["forward"][j],cloud["forward"][l])]
test=[q[k+2]-(X[j]+X[l])*q[k+1]+X[j]*X[l]*q[k]for k in range(2)]
assert any(0 not in t for t in test)
print("actual contact-free rank one on the chosen a,Q3-low,Q3-high chronology, all terminal normalization guards live")
