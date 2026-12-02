"""Exact implicit-function ingress without dividing at B(u)=0."""
from pathlib import Path
from flint import arb,ctx
from uz_release import core
from uz_contact_verify import X as X7,h,m,p,r,v,u,a,b0,c0,s,t,o,z,aQ
from uz_ad10 import D,dQ
import json

# These are ball enclosures of algebraic values from the exact prior root,
# not a Newton center alleged to be a root.
cts=[p,r,v,u,t,m(h['c']['vt']),a,b0,c0,s]
U=[D(x,tuple(aQ(i==j)for i in range(10)))for j,x in enumerate(cts)]
Q,g=core(*U,dQ)
M=json.loads((Path(__file__).resolve().parent/"uz_release_pre.json").read_text())
P=[list(map(aQ,a))for a in M]
assert all(0 in q.x for q in Q)
assert 0 in g['Bu'].x
assert 0 not in g['k']['L'](U[3]).x
assert 0 not in g['H1'][1].x
assert 0 not in g['Es'][0].x
assert 0 not in g['rat'].x
assert 0 not in g['k']['dx'][0].x
assert all(0 not in f.x for f in [*g['piv'],*g['pivS'],*g['g'],*g['sig'][5:8],g['star'][0]])
F=[list(q.d[:9])for q in Q]
Dcol=[q.d[9]for q in Q]
V=[-sum(x*y for x,y in zip(uu,Dcol))for uu in P]
delta=aQ("1e-40")
for i,uu in enumerate(P):
    assert sum(abs(aQ(i==j)-sum(x*F[k][j]for k,x in enumerate(uu)))for j in range(9))<delta
err=delta*sum(map(abs,V))/(1-delta)
read=g['oldGap']
T=read.d[9]+sum(a*b for a,b in zip(read.d[:9],V))
T=arb(T,sum(map(abs,read.d[:9]))*err)
assert aQ("16.73")<T<aQ("16.75"),T
print("true original nine-equation Jacobian has invertible chronological derivative: interval preconditioned error < 1e-40")
print("derivative of physical ξ−pu with respect to actual s is in (16.73, 16.75)")
print("local live exact off-B(u) manifold; no canonical coincidence or ordinary-order claim")
