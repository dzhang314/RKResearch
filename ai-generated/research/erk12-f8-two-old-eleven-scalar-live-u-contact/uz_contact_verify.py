"""Seven original real equations, every denominator guarded; no approximate solve."""
from pathlib import Path
from flint import arb,ctx
from uz_ad7 import aQ,dQ,D
from uz_contact import info,ar
import json

ctx.prec=760
P=json.loads((Path(__file__).resolve().parent/"uz_contact_center.json").read_text())
C=list(map(aQ,P["center"]));pre=[list(map(aQ,row))for row in P["pre"]]
eps=aQ("1e-100")
X=[D(arb(x,eps),tuple(aQ(i==j)for i in range(7)))for j,x in enumerate(C)]
FF,h=info(*X,dQ)
FC,_=info(*map(D,C),dQ)
cx=[sum(v*q.x for v,q in zip(row,FC))for row in pre]
assert max(map(abs,cx))<aQ("1e-157")
E=[[aQ(i==j)-sum(v*q.d[j]for v,q in zip(row,FF))for j in range(7)]for i,row in enumerate(pre)]
assert all(sum(map(abs,row))<aQ("1e-40")for row in E)
assert all(0 in f.x for f in FF)
m=lambda x:x.x
p,r,v,u,a,b0,c0=map(m,X)
roots=[a,b0,c0,v]
M=h['m'];c=M['c'];s,t=map(m,[c['s'],c['t']])
z,o=aQ(0),aQ(1)
for d in [*M["pivs"],*M["g"],c['pivot'],c['vt'],c['dx'][0],M['A1'],M['Axi'],
          M['Bprime'],M['ct'],M['xstar'][0],*h['dpiv'],*h['sig'][5:8]]:
    assert 0 not in d.x
for d in [*M["rs"],*c['raw_high']]:
    assert 0 in d.x and abs(d.x)<aQ("1e-68")
mul,lp,nd,ev,ip,J,dv=ar(aQ)
Y=[*map(m,h['Y']),z,o]
assert min(abs(x-y)for i,x in enumerate(Y)for y in Y[:i])>aQ(".058")
assert a<b0<c0<v
g=[];mass=[]
for i,x in enumerate(Y):
    N=nd(y for j,y in enumerate(Y)if j!=i)
    g.append(J(N));mass.append(g[-1]/ev(N,x))
assert min(map(abs,mass))>aQ("1.27e-7")
assert any(q<0 for q in mass)and any(q>0 for q in mass)
a0,b1,h0=[list(map(m,h[k]))for k in ['K','J','L']]
assert any(0 not in v for v in [m(h['sig'][7])*a-m(h['sig'][6])*b for a,b in zip(b1,h0)])
print("exact 7D cube: center displacement < 1e-157, contraction <1e-40")
print("physical all-distinct signed mesh min gap > .058; min mass > 1.27e-7")
print("p,r,v,u:",*(x.str(15,radius=False)for x in [p,r,v,u]),"true t:", (p*t).str(15,radius=False))
print("actual terminal A,B,C:",*(x.str(15,radius=False)for x in roots[:3]))
print("all original t/r roots and old shape live, terminal rank drops to one not zero")
