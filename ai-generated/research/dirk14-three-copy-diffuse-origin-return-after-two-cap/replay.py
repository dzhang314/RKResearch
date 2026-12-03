#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
import sys
import sympy as S

base=Path(sys.argv[1]).resolve() if len(sys.argv)==2 else Path(__file__).resolve().parents[1]
leaf=base/"dirk14-three-copy-diffuse-erased-third-sixth-cap"
m=(leaf/"SHA256SUMS").read_bytes()
assert sha256(m).hexdigest()=="8318d9ec63825ddad743b1cfce4bc51d474e67d277348b7378dbf29702c8c855"
for line in m.decode().splitlines():
    h, name=line.split(maxsplit=1)
    assert sha256((leaf/name).read_bytes()).hexdigest()==h

src=(leaf/"replay.py").read_text()
start="from sympy.polys.fields import field\n"
assert src.count(start)==1 and src.count('\nprint("Sixth contact:')==1
ns={"S":S}
exec(compile(start+src.split(start)[1].split('\nprint("Sixth contact:')[0],str(leaf/"replay.py"),"exec"),ns)
rs,us,zs=S.symbols("r u z")
C=S.cancel
def at(q):return C(q.as_expr().subs(us,0))
r,t,v,gv,A4,K4,D = (ns[n] for n in ("r","t","v","k","A4","K4","D"))
assert C(at(t)+rs**2*(rs-2)/(6*(2*rs-1)))==0
assert C(at(v)+rs*(rs+1)/(rs*rs-4*rs+1))==0
for f0 in ("D3","D4","D5","m0","m1","m2"):
    for x in ns[f0]:
        n,d=x.as_expr().as_numer_denom()
        assert d.subs(us,0)!=0
s0,sr=-1/(rs-1),1/(rs*(rs-1))
assert C(s0+rs*sr)==0 and C(s0+rs**2*sr)==1
for j in (3,4,5):
    assert C(s0+sr*rs**j-sum(rs**i for i in range(j-1)))==0
assert C(at(D)-zs**4*(zs-rs)*(zs-1)*((rs*rs-4*rs+1)*zs+rs*(rs+1))**3/(60*(2*rs-1)*(rs-2)*(rs*rs-4*rs+1)*(5*rs*rs-14*rs+5)))==0
print("Exact u=0 specialization of the true third-return taps, separated fourth shape, and full raw next determinant.")
