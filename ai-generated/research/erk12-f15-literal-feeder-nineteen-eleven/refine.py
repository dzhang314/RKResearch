"""Numeric discovery only; the proof reads a printed rational center."""
import json
from mpmath import mp
from scalar import eq

mp.dps=250
z0=[".07089213007290507",".8121981780829879",
    ".4676861617133138",".808337183821194","3.8517666094916208","8.299779909151637"]
x=mp.findroot(lambda *s:eq(s,mp.mpf(1)),tuple(map(mp.mpf,z0)),tol=mp.mpf("1e-230"),maxsteps=50)
v,r=eq(x,mp.mpf(1),True)
assert max(map(abs,v))<mp.mpf("1e-220")
print("rho,e,w,a,u/rho,y/rho",*[mp.nstr(s,27)for s in x])
print("z,omega,old y tape, beta",*[mp.nstr(r[s],25)for s in ("z","om","kt","beta")])
print("original 3 high taps",*[mp.nstr(s,23)for s in r["ht"]])
print("original lower, causal and mesh guards",*[mp.nstr(s,12)for s in r["guards"]])
J=mp.matrix([[mp.diff(lambda xx:eq([x[k]if j!=k else xx for k in range(6)],mp.mpf(1))[i],x[j])for j in range(6)]for i in range(6)])
print("raw inverse/J infinity norm estimates",mp.nstr(mp.mnorm(J**(-1),'inf'),12),mp.nstr(mp.mnorm(J,'inf'),12))
with open("root.json","w")as f:json.dump([mp.nstr(s,226)for s in x],f,indent=2);f.write("\n")
