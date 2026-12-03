#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
from sys import argv

root = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parents[1]
dep = root / "dirk14-three-copy-diffuse-common-pole-factor-cap"
m = (dep/"SHA256SUMS").read_bytes()
assert sha256(m).hexdigest() == "9fc83fe52fa9e30d2341bfda56c65382cb2201da3d492e4e4e2b8e484696adda"
for line in m.decode().splitlines():
    h,n=line.split()
    assert sha256((dep/n).read_bytes()).hexdigest()==h
p=dep/"replay.py"
exec(compile(p.read_text(),str(p),"exec"))

raw=phys/V7
def conjugate(e):
    return E(e.a-e.b*l,-e.b)
for X,Q,N in [(j,V7**2,pu*L2*L3*C7*J7),(s,V7,pu*L2*L3*C7*R9)]:
    Y=E(K(Q))*conjugate(X)
    Z0=K(Q)*norm(X)
    assert only(lcm_den(Y),raw)
    assert only(Z0.d,raw)
    assert only(Z0.n,N)
    assert X*Y==E(Z0)
    assert divs(V7,lcm_den(X))
assert only(lcm_den(d),raw)
print("Both scaled norms and conjugates are finite on the original guards at V7 = 0.")

r0=V7.resultant(J7,2);r1=V7.resultant(R9,2);r2=J7.resultant(R9,2)
G=r0.gcd(r1).gcd(r2)
assert normalized(G)==normalized(L3)
print("The three distinct norm factors cannot vanish together at V7 = 0 unless the guarded r^3 - 6t vanishes.")
