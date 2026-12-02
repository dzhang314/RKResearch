"""Outward isolated real witness to the five projected gates and separated causal sixth read."""
from pathlib import Path
import json
from flint import arb,arb_mat
from real6 import aQ,D,dQ,rq,sqrt
from kernel import ndim6
from math import prod

data=json.loads(Path(__file__).with_name("live.json").read_text())
z,o=aQ(0),aQ(1)
jj=[0,1,3,4,5]
rad=rq(1,10**88)
def argument(C,wide):
    u=D(aQ(*data["fixed"]))
    v=[D(arb(rq(x),rad) if wide else aQ(x),tuple(arb(int(i==j))for j in range(6)))for i,x in zip(jj,C)]
    return v[:2]+[u]+v[2:]
def gate(wide):
    return ndim6(argument(data["center"],wide),dQ,sqrt)
F,FC=gate(True),gate(False)
C=[[aQ(x)for x in row]for row in data["inverse"]]
A=[[sum(a*b.d[j]for a,b in zip(row,F))for j in jj]for row in C]
assert all(sum(abs(v-int(i==j))for j,v in enumerate(row))<aQ("1e-44")for i,row in enumerate(A))
assert all(abs(sum(a*b.x for a,b in zip(row,FC)))<aQ("1e-125")for row in C)
print("nonzero-release exact projected zero: u_phys=-53/500, 5D radius 1e-88, displacement <1e-125, contraction <1e-44")
box=[x.x for x in argument(data["center"],True)]
def sr(x):
    assert x>0
    return x.sqrt()
out,d=ndim6(box,aQ,sr,True,True)
assert all(0 in v for v in out[:5])
assert 0 not in out[-1]
assert aQ("-.003193")<d["eps"]<aQ("-.003192")
assert -aQ(".000136")<d["rank"]<-aQ(".000135")
for val in [*d["d"],d["pure"],d["pay"],d["d"][0]+o/6,d["g"],d["k"],d["beta"],*d["tW"],*d["tT"],*d["tR"]]:
    assert 0 not in val
Y=d["Y"]; dp=d["d"]; P=d["Ps"]; gc=d["gy"]
a,b=[p*d["tau"]for p in d["full"][6:]]
clocks=[z,o]+d["full"]
clocks.sort(key=lambda a:float(a.mid()))
assert all(u+aQ(".0167")<v for u,v in zip(clocks,clocks[1:]))
def pm(f,g):
    h=[z]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):h[i+j]+=a*b
    return h
def nd(A):
    P=[o]
    for a in A:P=pm(P,[-a,o])
    return P
def ev(P,y):
    x=z
    for a in reversed(P):x=x*y+a
    return x
def J(P,y=o):return y*ev([a/(i+1)for i,a in enumerate(P)],y)
masses=[]
for i,y in enumerate(clocks):
    others=[u for j,u in enumerate(clocks)if j!=i]
    w=J(nd(others))/prod(y-u for u in others)
    assert abs(w)>aQ(".029")
    masses.append(w)
assert any(v<0 for v in masses) and any(v>0 for v in masses)
print("strict early projected guards: all ten true masses |b|>.029, clocks separated >.0167, independent physical (w,t) r donor determinant")
