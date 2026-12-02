"""Outward isolated real witness to all six actual causal early gates."""
from pathlib import Path
import json
from flint import arb,arb_mat
from real6 import aQ,D,dQ,rq,sqrt
from kernel import ndim6
from math import prod

data=json.loads(Path(__file__).with_name("full6.json").read_text())
z,o=aQ(0),aQ(1)
jj=list(range(6))
rad=rq(1,10**90)
def argument(C,wide):
    return [D(arb(rq(x),rad) if wide else aQ(x),tuple(arb(int(i==j))for j in range(6)))for i,x in enumerate(C)]
def gate(wide):
    return ndim6(argument(data["center"],wide),dQ,sqrt,False,True)
F,FC=gate(True),gate(False)
C=[[aQ(x)for x in row]for row in data["inverse"]]
A=[[sum(a*b.d[j]for a,b in zip(row,F))for j in jj]for row in C]
assert all(sum(abs(v-int(i==j))for j,v in enumerate(row))<aQ("1e-39")for i,row in enumerate(A))
assert all(abs(sum(a*b.x for a,b in zip(row,FC)))<aQ("1e-131")for row in C)
print("exact original six-gate causal zero: 6D radius 1e-90, displacement <1e-131, contraction <1e-39")
box=[x.x for x in argument(data["center"],True)]
def sr(x):
    assert x>0
    return x.sqrt()
out,d=ndim6(box,aQ,sr,True,True)
assert all(0 in v for v in out)
assert aQ(".35490")<d["eps"]<aQ(".35492")
assert aQ(".00003306")<d["rank"]<aQ(".00003307")
for val in [*d["d"],d["pure"],d["pay"],d["d"][0]+o/6,d["g"],d["k"],d["beta"],*d["tW"],*d["tT"],*d["tR"]]:
    assert 0 not in val
Y=d["Y"]; dp=d["d"]; P=d["Ps"]; gc=d["gy"]
a,b=[p*d["tau"]for p in d["full"][6:]]
clocks=[z,o]+d["full"]
clocks.sort(key=lambda a:float(a.mid()))
assert all(u+aQ(".01126")<v for u,v in zip(clocks,clocks[1:]))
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
    assert aQ(".0302")<abs(w)<aQ("1.987")
    masses.append(w)
assert any(v<0 for v in masses) and any(v>0 for v in masses)
print("strict original causal guards: all ten masses |b|>.0302, clocks separated >.01126, original (w,t) donor and pooled p2→w release live")
