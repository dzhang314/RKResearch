#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
import sys

base=Path(sys.argv[1]).resolve()if len(sys.argv)==2 else Path(__file__).resolve().parents[1]
leaf=base/"dirk14-three-copy-diffuse-generic-regular-sixth-cap"
manifest=(leaf/"SHA256SUMS").read_bytes()
assert sha256(manifest).hexdigest()=="6f853dde3338bb10305ef870b68ed036dd3a1e8451c3728aba995e7dccd5d9a2"
for ln in manifest.decode().splitlines():
    dig,name=ln.split(maxsplit=1)
    assert sha256((leaf/name).read_bytes()).hexdigest()==dig
src=(leaf/"replay.py").read_text()
key="xx=xs+[v];gg=gs+[gv]"
assert src.count(key)==1
src=src.replace(key,"oldJ,oldS=J0,S0\n"+key)
ns={"print":lambda *a,**k:None}
exec(compile(src,str(leaf/"replay.py"),"exec"),ns)
globals().update({k:v for k,v in ns.items()if not k.startswith("__") and k!="print"})

# Recompute the same live outputs in P^4, in a scale also finite at
# a true erased receiver. Every denominator is bound in the proof.
tau=-val(oldS,v)/val(oldJ,v)
assert tau*gv==1
Pv=val(p,v)
Gamma=1-tau*Pv
self=(val(m0,v)-val(SC(p),v)-tau*val(J(p),v))/Gamma
assert self==T[-1]
rhs=[tau*v-tau*self, tau*v*v/2-tau*self*v,
     tau*v**3/3+1-tau*self*v*v, tau*v**4/4+val(d3,v)-tau*self*v**3]
beta=taps(xs,rhs)
assert beta==[tau*x for x in T[:-1]]
d5p=dot(beta,[x**5 for x in xs])+tau*self*v**5-tau*v**6/6
m2p=dot(beta,[x*x*h for x,h in zip(xs,gs)])+self*v*v
assert val(D5,v)==d5p and val(M2,v)==m2p
print("The normalized original fourth self, earlier taps, and two high targets have a finite chart at zero scalar weight.")

alpha=P[4]
assert alpha==(gv-Pv)/val(F4,v)
assert sub(Q,sc(P,v))==mul([-v,o],p)
proj=mul([-v,o],p)
firstJ=add(Jstar(F4),sc(Jstar(p),tau*val(F4,v)/Gamma))
firstS=add(Tstar(F4,D5),sc(add(sub(Tstar(p,D5),m1),sh(m0)),tau*val(F4,v)/Gamma))
secondJ=Jstar(proj)
secondS=add(sub(Tstar(proj,D5),M2),add(sc(m1,v),sub(sh(m1),sc(sh(m0),v))))
assert firstJ==sc(J0,1/alpha) and firstS==sc(S0,1/alpha)
assert secondJ==sub(J1,sc(J0,v)) and secondS==sub(S1,sc(S0,v))
raw=sub(mul(firstJ,secondS),mul(secondJ,firstS))
rho=M2[3]-m1[2]
assert raw==sc(hull([z0,z0,z0,o,r,u,v,v,v]),rho/30)
assert rho*theta==A*g
print("The exact first-row renormalization transfers the full determinant and its live physical coefficient without dividing at erasure.")
