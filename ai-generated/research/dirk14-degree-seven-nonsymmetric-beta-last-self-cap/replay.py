"""Outward, division-free late-self compatibility tests for all four roots."""
import contextlib
from hashlib import sha256
import io
from pathlib import Path
from runpy import run_path

pred=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-nonsymmetric-beta-density-scalar"
assert sha256((pred/"SHA256SUMS").read_bytes()).hexdigest()==(
    "f7ea4882a7ea368eb7ea9dcfb271f17c94572c664f7702417dcbba93de076f4f"
)
assert sha256((pred/"replay.py").read_bytes()).hexdigest()==(
    "ee188c225cc89d762904acc88b7ad5be7012759b6487a035bb856d46898e2b9a"
)
with contextlib.redirect_stdout(io.StringIO()):
    D=run_path(str(pred/"replay.py"))
B,O,Z,nz,dot,ev,im,det=(D[k] for k in ("B","O","Z","nz","dot","ev","im","det"))
mu,mm,H,ZBOX=[D[k] for k in ("mu","mm","H","ZBOX")]


def product(a,b):
    f=[Z]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            f[i+j]+=u*v
    return f


def P(k):
    s=[-mm[i+k] for i in range(3)]
    d=nz(det(H))
    a=[det([[s[i] if j==z else H[i][j] for j in range(3)]for i in range(3)])/d
       for z in range(3)]
    return [Z]+a+[Z]*(k-4)+[O]


def J(f):
    return [Z]+[a/(i+1)for i,a in enumerate(f)]

Pk=[P(4),P(5)]
boxes=[("-2.289e-13","-2.287e-13"),
       ("-6.645e-12","-6.643e-12"),
       ("-3.919e-11","-3.916e-11"),
       ("-7.369e-11","-7.366e-11")]
for i,(z,(lo,hi)) in enumerate(zip(ZBOX,boxes),1):
    # Synthetic division by the exact root inside the isolated box.
    base=[Z]*6
    base[-1]=O
    for j in range(5,0,-1):
        base[j-1]=mu[j]+z*base[j]
    assert 0 in mu[0]+z*base[0]
    aa=[im(product(base,f))for f in Pk]
    cc=[im(product(base,J(f)))for f in Pk]
    assert all(0 not in x for x in aa)
    cross=aa[0]*cc[1]-aa[1]*cc[0]
    assert B(lo)<cross<B(hi)
    print(f"Orientation {i}: both original self coefficients live; exact cross residual in ({lo},{hi}).",flush=True)
