#!/usr/bin/env python3
"""Later-repeat eight-contact Sylvester certificate with both second-high radicals."""
from hashlib import sha256
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[1]
for name,h in (
    ("dirk14-later-repeat-reverse-eleven","08096ad1e9291161a8af714e57875ca33de676ab3b64a95c82e81d6b5c14f72e"),
    ("dirk14-twenty-polar-root-diagnostic","9a8d66ab32221a602329a3ea89b0043aa042e38934a3f2ab59595473691d8789"),
    ("dirk14-twenty-fixed-head-scalar-obstruction","c0bb968e01a97a8af0a00fcb70f8cfb58ffc2ce10227dd47437e4f24c4ce71d0"),
):
    p=base/name/"SHA256SUMS"
    blob=p.read_bytes()
    assert sha256(blob).hexdigest()==h
    for line in blob.decode().splitlines():
        v,f=line.split(maxsplit=1)
        assert sha256((p.parent/f).read_bytes()).hexdigest()==v
sys.path.insert(0,str(base/"dirk14-later-repeat-reverse-eleven"))
from later import ingress
from chart import B, Mx, ctx, dp, jac, nz, prod, rat
ctx.dps=170
for orientation,lb,ub in ((-1,6455,6456),(1,3666484,3666485)):
    ys,hs,U,*_=ingress(rat(1,2),rat(-1,3),rat(-1,12),(-1,-1,-1,orientation,-1))
    ds=[y*U(y)/(h*prod(y-z for j,z in enumerate(ys) if i!=j))
        for i,(y,h) in enumerate(zip(ys,hs))]
    F,G=[[(jac(j)[k]*dp(ds,[y**k for y in ys])).v for k in range(j+1)] for j in (5,6)]
    F=[x/abs(nz(F[-1])) for x in F]
    G=[x/abs(nz(G[-1])) for x in G]
    D=Mx([[(F[i-j] if 0<=i-j<6 else B(0)) for j in range(6)]+
          [(G[i-j] if 0<=i-j<7 else B(0)) for j in range(5)] for i in range(11)])
    assert lb<D.det()<ub
    print(f"Second-high orientation {orientation:+}: degrees 5 and 6; exact normalized determinant in ({lb},{ub}).")
