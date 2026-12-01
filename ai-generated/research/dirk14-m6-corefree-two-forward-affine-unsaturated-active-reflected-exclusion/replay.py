#!/usr/bin/env python3
"""All ordered distinct active-polynomial label triples, exact finite arithmetic."""
from hashlib import sha256
from math import isqrt,prod
from os import environ,pathsep
from pathlib import Path
from runpy import run_path
try:
    if environ.get("RK_DIRK14_STDLIB_ONLY"): raise ImportError
    from flint import nmod_mat
except ImportError:
    nmod_mat=None
if environ.get("RK_DIRK14_REQUIRE_FLINT"): assert nmod_mat is not None

here=Path(__file__).resolve().parent
pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
roots=tuple(Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
environ["RK_M5_INPUT_ROOTS"]=pathsep.join(map(str,roots))

def load(tag):
    root=next(r/tag for r in roots if (r/tag/"SHA256SUMS").is_file()
              and sha256((r/tag/"SHA256SUMS").read_bytes()).hexdigest()==pins[tag])
    src=root/"replay.py"
    files={f.removeprefix("*"):h for h,f in
           (row.split(maxsplit=1) for row in (root/"SHA256SUMS").read_text().splitlines())}
    assert sha256(src.read_bytes()).hexdigest()==files["replay.py"]
    return run_path(str(src))

deps=load("dirk14-m6-corefree-two-forward-affine-unsaturated-inactive-two-ghost-exclusion")
lib=deps["lib"]
FF, Ext, E, pairtowers, det_int=(deps[name] for name in ("FF","Ext","E","pairtowers","det_int"))

def models(B,rs,a,rho):
    P=B.hull(r for r in rs if r!=a)
    F=lib["models"](B,rs,a)[1]
    u=tuple(r for r in rs if r not in (a,rho))
    t=B.mul([0,1],P)
    H=B.interp(u,[B.div(B.J(t,r),B.ev(F,r)) for r in u])
    guards=[H[3],B.ev(H,0),B.ev(H,a),B.ev(H,rho)]
    assert all(guards)
    Hm=B.scale(B.div(1,H[3]),H)
    f=B.mul(Hm,B.hull((a,rho)))
    assert len(f)==6 and f[5]==1
    return f,guards

def determinant(p,f):
    A0=FF(p)
    Ax,Ay,x,y,f2=pairtowers(f,A0)
    Az=Ext(Ay,[r.v for r in f2])
    x,y,z=x.lift(Az),y.lift(Az),E(Az,Az.var())
    dz=z*(x*x+y*y-4*x*y)+x*y*(x+y)
    cols=dz.cols()
    assert len(cols)==60 and all(len(c)==60 for c in cols)
    d=det_int(cols,p)
    assert d
    if nmod_mat is not None:
        # The column list is interpreted as the transpose, same determinant.
        assert int(nmod_mat(cols,p).det())==d
    return d

for p in lib["PLACES"]:
    assert 429%p and all(p%d for d in range(2,isqrt(p)+1))
    B,QQ=lib["Arithmetic"](p),lib["Arithmetic"]()
    R=tuple(r for r in range(p) if B.ev(lib["D"],r)==0)
    assert len(R)==6 and 0 not in R and 1 not in R
    assert B.scale(429,B.hull(R))==[x%p for x in lib["D"]]
    rows=[]
    for a in R:
        for rho in R:
            if rho==a: continue
            f,guards=models(B,R,a,rho)
            f0,g0=models(QQ,R,a,rho)
            assert f==[lib["red"](c,p) for c in f0]
            assert guards==[lib["red"](c,p) for c in g0]
            d=determinant(p,f)
            print(f"{p} clean {a} pole {rho}: guards {guards}, rank 60 determinant {d}")
            rows.append([*guards,d])
    assert len(rows)==30
    print(f"{p}: products of 30 choices {[prod(col)%p for col in zip(*rows)]}",flush=True)
print("Exact stdlib modular Gaussian and rational specialization verified."+
      (" Independent FLINT nmod_mat determinants agree." if nmod_mat else " Standard library only."))
