"""Numeric refinement only, before a separate outward certificate."""
import json
from mpmath import mp
from scalar import eq

mp.dps=260
seed=[".08489353778376242","2.496876993475384","5.326431464975575","6.542889958530815",".2646160574740718","2.5251887848577668",".9151119481392849"]
r=mp.findroot(lambda *v:eq(v,mp.mpf(1)),tuple(map(mp.mpf,seed)),tol=mp.mpf("1e-240"),maxsteps=50)
f,d=eq(r,mp.mpf(1),True)
assert max(map(abs,f))<mp.mpf("1e-225")
print("canonical real root",*[mp.nstr(v,23)for v in r])
print("actual h,e,z,w,a,lower amplitude, degree7 coefficient, scalar offsets, y tap",
      *[mp.nstr(d[k],20)for k in ("h","e","z","w","a","om","lead7","eps12","eps13","ky")])
print("first still unpaid next original high gate",mp.nstr(d["cross"],28))
print("all physical base scalar and actual low-source guards",*[mp.nstr(v,12)for v in d["guards"]])
with open("root.json","w")as f:json.dump([mp.nstr(v,234)for v in r],f,indent=2);f.write("\n")
