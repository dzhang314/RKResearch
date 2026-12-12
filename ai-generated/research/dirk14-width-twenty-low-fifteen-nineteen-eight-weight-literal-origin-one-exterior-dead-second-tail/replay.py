#!/usr/bin/env python3
"""Exact degree-36 proper-clock ratio norm and its simple residue at nineteen."""
from hashlib import sha256
from math import lcm
from os import environ,pathsep
from pathlib import Path
import sys

from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from sympy import Matrix, Rational, expand, symbols


NORM="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm"
ROLES=tuple((i,j) for i in range(7) for j in range(7) if i!=j)
assert len(ROLES)==42


def source():
    here=Path(__file__).resolve().parent
    pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
    roots=tuple(Path(r).resolve() for r in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    sub=next(r/NORM for r in roots if (r/NORM/"SHA256SUMS").is_file() and
             sha256((r/NORM/"SHA256SUMS").read_bytes()).hexdigest()==pins[NORM])
    manifest=dict((n,h) for h,n in (s.split(maxsplit=1)
                                    for s in (sub/"SHA256SUMS").read_text().splitlines()))
    payload=(sub/"replay.py").read_bytes()
    assert sha256(payload).hexdigest()==manifest["replay.py"]
    ns={"__name__":"checked_comparison_norm"}
    exec(compile(payload,NORM+"/replay.py","exec"),ns)
    return ns


def pair(a,r,direct):
    if direct:
        return a*(a*(35*a-60*r)+30*r*r)-4*r*r*r
    return 35*a**3-60*a*a*r+30*a*r*r-4*r**3


def norm(roots,direct):
    fs=[pair(roots[i],roots[j],direct) for i,j in ROLES]
    z=1
    for c in fs:z=z*c
    return z,fs


def gram_coeff():
    x=symbols("x")
    H=Matrix([[Rational(1,3+i+j)-x*Rational(1,2+i+j)
               for j in range(3)] for i in range(3)])
    assert expand(H.det()+pair(x,1,False)/1512000)==0


def verify_prime(ns,direct):
    p=59
    K=fmpz_mod_poly_ctx(p)
    assert ns["J7"][-1]%p!=0
    ns["DEGREE"]=36
    ns["norm"]=lambda t,roots,p_,direct0:norm(roots,direct0)
    vals=ns["prime_values"](p,direct)
    poly=ns["interpolate"](vals,p,direct)
    assert poly.degree()==36 and all(poly(t)==a for t,a in enumerate(vals))
    coeff=[int(a) for a in poly.coeffs()]
    assert K(coeff).is_irreducible()
    print(f"p=59 degree=36 irreducible lc={coeff[-1]} coefficient sha256={sha256(bytes(coeff)).hexdigest()}")


def verify_local(ns,direct):
    p,t=19,9
    K=fmpz_mod_poly_ctx(p)
    assert ns["J7"][-1]%p!=0
    W=[a+t*b for a,b in zip(ns["J7"],ns["J6"]+[0])]
    fac=K(W).factor()[1]
    assert all(e==1 for _,e in fac)
    degrees=sorted(f.degree() for f,e in fac)
    assert degrees==[1,1,5]
    F=fq_default_ctx(p,lcm(*degrees),var="z",fq_type="FQ_NMOD")
    R=fq_default_poly_ctx(F)
    roots=ns["split"](R,W,False)
    ev,evd,jet=ns["ev"],ns["ev_derivative"],ns["FirstOrder"]
    jets=[jet(r,-ev(ns["J6"],r)/evd(W,r)) for r in roots]
    value,v=norm(jets,direct)
    zeros=[(roots[i],roots[j],z.dx) for (i,j),z in zip(ROLES,v) if z.x==0]
    assert zeros==[(F(13),F(14),F(4))]
    assert value.x==0 and value.dx!=0 and value.dx**p==value.dx
    out=[a for a in range(p) if value.dx==a]
    assert len(out)==1
    print(f"p=19 parameter=9 squarefree W={degrees}; one factor (13,14), derivative=4; norm derivative={out[0]}")


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    direct=bool(sys.argv[1:])
    ns=source()
    gram_coeff()
    verify_prime(ns,direct)
    verify_local(ns,direct)
    print("All characteristic-zero roots of the ratio norm admit the forbidden place.")
