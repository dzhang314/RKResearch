"""Replay the certified sameg-veto case over the pinned honest-e inlet."""
from pathlib import Path
from hashlib import sha256
import runpy

src = Path(__file__).resolve().parents[1] / "erk12-child4-honest-e-width10" / "verify.py"
assert sha256(src.read_bytes()).hexdigest() == "65a51b111cd246aeeb626e30450147e857ed662de1c30bcd0bd2a0d4ffd6f393"
w = runpy.run_path(str(src))
P, r4n, r5n, A10, add, g, O, prod, cache = (w[key] for key in ("P","r4n","r5n","A10","add","g","O","prod","cache"))

qsame=r4n+[r4n[-1]/2];qsame[-2]=qsame[-1]
Asame=add(A10,qsame,r5n)
assert P.clocks(Asame)[-1]==g
F,U=P.engine(Asame)
assert all(U(t)[-1]==U(t)[-2]for S in P.layers[:5]for t in S)
assert P.check(Asame,qsame,4,6)==P.unscaled(Asame,qsame,4,6)==37
@cache
def phi(t):
    vv=[phi(u)for u in t]
    return [prod((P.dot(v,w[:i])for w in vv),start=O)for i,v in enumerate(Asame)]
bad=[]
for t in sorted(P.layers[6]):
    d=P.dot(qsame,F(t))-P.beta(6,4)
    d0=P.dot(qsame,phi(t))-P.beta(6,4)*7/P.density(t)
    assert d*7/P.density(t)==d0
    if d!=0:bad.append((t,d))
assert len(bad)==9 and set(t for t,_ in bad)=={tuple(sorted(((),u)))for u in P.layers[4]}
assert all(not v.encl().contains(0)for t,v in bad)
for t,z in bad:print(t,z.encl().str(10))
print('fixed same-g shadow preserves all order-six identities but exactly nine original order-seven failures remain')
