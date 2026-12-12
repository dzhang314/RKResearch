#!/usr/bin/env python3
"""Degree-120 invariant-mask norm and its simple quadratic residue."""

from hashlib import sha256
from math import lcm
from os import environ,pathsep
from pathlib import Path
import sys

from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,nmod_poly

NORM="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm"
DEGREE=120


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


def quartic(a,b,r):
    s=a+b
    p=a*b
    return 2*r**4-8*r**3*s+23*r*r*p+7*r*r*s*s-35*r*s*p+35*p*p


def primitive_form(a,b,r,p):
    c=a+b
    d=a*b
    k=[-420//((j+4)*(j+5))*r*r + 420//((j+3)*(j+4))*r*c
       -420//((j+2)*(j+3))*d for j in range(3)]
    return (k[0]*k[2]-k[1]*k[1])*pow(7,-1,p)


def norm(ns,roots,p,direct):
    product=1
    factors=[]
    for i,j,k in ns["ROLES"]:
        a,b,r=roots[i],roots[j],roots[k]
        d=primitive_form(a,b,r,p) if direct else quartic(a,b,r)
        product=product*d
        factors.append(d)
    return product,factors


def verify_prime(ns,p,degrees,direct):
    assert ns["J7"][-1]%p!=0 and p>DEGREE+1
    vals=ns["prime_values"](p,direct)
    pol=ns["interpolate"](vals,p,direct)
    assert pol.degree()==DEGREE and all(pol(t)==a for t,a in enumerate(vals))
    assert pol.gcd(pol.derivative()).degree()==0
    lead,factors=pol.factor()
    assert sorted((f.degree(),e) for f,e in factors)==[(d,1) for d in degrees]
    K=fmpz_mod_poly_ctx(p)
    prod=nmod_poly([lead],p)
    opts={0}
    for f,e in factors:
        assert K([int(x) for x in f.coeffs()]).is_irreducible()
        prod*=f**e
        opts|={d+f.degree() for d in opts}
    assert prod==pol
    cs=bytes(int(a) for a in pol.coeffs())
    print(f"p={p} degree={DEGREE} lc={int(lead)} irreducible factors={degrees}, coefficient sha256={sha256(cs).hexdigest()}")
    return opts


def verify_local(ns,direct):
    p=19
    K=fmpz_mod_poly_ctx(p)
    U=K([2,18,1])
    assert U.is_monic() and U.is_irreducible()
    F2=fq_default_ctx(modulus=U,var="u",fq_type="FQ_NMOD")
    R2=fq_default_poly_ctx(F2)
    t=1-2*F2.gen()
    assert t*t+7==0 and t**p!=t
    J6,J7=ns["J6"],ns["J7"]
    w=[a+t*b for a,b in zip(J7,J6+[0])]
    fs=R2(w).factor()[1]
    ds=sorted(f.degree() for f,e in fs)
    assert all(e==1 for _,e in fs) and sum(ds)==7
    F=fq_default_ctx(p,2*lcm(*ds),var="z",fq_type="FQ_NMOD")
    R=fq_default_poly_ctx(F)
    u=ns["split"](R,[2,18,1],False)[0]
    t=1-2*u
    w=[a+t*b for a,b in zip(J7,J6+[0])]
    roots=ns["split"](R,w,False)
    assert all(r!=0 for r in roots)
    ev,evd,jet=ns["ev"],ns["ev_derivative"],ns["FirstOrder"]
    roots=[jet(r,-ev(J6,r)/evd(w,r)) for r in roots]
    value,fs=norm(ns,roots,p,direct)
    assert value.x==0 and value.dx!=0 and sum(f.x==0 for f in fs)==1
    slope=[(a,b) for a in range(p) for b in range(p) if a+b*u==value.dx]
    assert len(slope)==1
    print(f"p=19 t=1-2u, u^2-u+2=0: W factor degrees={ds}, one vanishing role, N'={slope[0]}")


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    direct=bool(sys.argv[1:])
    ns=source()
    ns["DEGREE"]=DEGREE
    # Reuse only split and interpolation infrastructure, not prior arithmetic.
    ns["norm"]=lambda t,roots,p,direct0:norm(ns,roots,p,direct0)
    a=verify_prime(ns,127,[5,10,37,68],direct)
    b=verify_prime(ns,137,[2,118],direct)
    assert a&b=={0,120}
    verify_local(ns,direct)
    print("Invariant-mask primitive norm irreducible; all parameter roots have a forbidden quadratic place.")
