"""Numeric discovery only; the proof reads a printed rational center."""
import json
from mpmath import mp
from scalar import eq

mp.dps=250
z0=[".08848172202556234",".8786448753983714",".29841094014914454",
    ".5122388446589367",".7289852935701228"]
x=mp.findroot(lambda *s:eq(s,mp.mpf(1)),tuple(map(mp.mpf,z0)),tol=mp.mpf("1e-230"),maxsteps=50)
v,r=eq(x,mp.mpf(1),True)
assert max(map(abs,v))<mp.mpf("1e-220")
print("rho,h,e,w,a",*[mp.nstr(s,27)for s in x])
print("z,omega,old y tape, beta",*[mp.nstr(r[s],25)for s in ("z","om","kt","beta")])
print("original 3 high taps",*[mp.nstr(s,23)for s in r["ht"]])
print("original lower, causal and mesh guards",*[mp.nstr(s,12)for s in r["guards"]])
J=mp.matrix([[mp.diff(lambda xx:eq([x[k]if j!=k else xx for k in range(5)],mp.mpf(1))[i],x[j])for j in range(5)]for i in range(5)])
print("raw inverse/J infinity norm estimates",mp.nstr(mp.mnorm(J**(-1),'inf'),12),mp.nstr(mp.mnorm(J,'inf'),12))
with open("root.json","w")as f:json.dump([mp.nstr(s,226)for s in x],f,indent=2);f.write("\n")
