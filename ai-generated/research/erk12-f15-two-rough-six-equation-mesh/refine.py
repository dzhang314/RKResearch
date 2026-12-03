"""Discovery/refinement, not the existence check."""
from scalar import eq
from mpmath import mp
import json

mp.dps=250
seed=[".28430668525232367",".964390779781397","-1.9101774532684304",
      ".27660400738723684",".8998295070318358",".18441468528755273"]
x=mp.findroot(lambda *row: eq(row,mp.mpf(1)),tuple(map(mp.mpf,seed)),tol=mp.mpf("1e-230"),maxsteps=50)
v,r=eq(x,mp.mpf(1),True)
assert max(map(abs,v))<mp.mpf("1e-220")
print([mp.nstr(v,29)for v in x])
print("a b hightap",*[mp.nstr(r[j],30)for j in ["a","b","hightap"]])
print("rough roots",*[mp.nstr(s,26)for s in sorted(mp.polyroots(r["LL"][::-1],maxsteps=100))])
print("literal pivots",*[mp.nstr(a,12)for a in r["guards"]])
J=mp.matrix([[mp.diff(lambda xx: eq([x[k]if j!=k else xx for k in range(6)],mp.mpf(1))[i],x[j]) for j in range(6)] for i in range(6)])
print("raw inverse/J max norm estimates",mp.nstr(mp.mnorm(J**(-1),'inf'),12),mp.nstr(mp.mnorm(J,'inf'),12))
with open("moving_root.json","w") as f:json.dump([mp.nstr(c,226)for c in x],f,indent=2);f.write("\n")
