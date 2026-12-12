#!/usr/bin/env python3
"""Replay the Radau fixed-grid Galois orbit checks using pinned proof engines."""
from hashlib import sha256
from math import comb
from os import environ, pathsep
from pathlib import Path
import sys


PREFIX="dirk14-width-twenty-low-fifteen-nineteen-"
ROOTS=(1183,3060,5614,14945,34802,41996,58713)
P0=77569
EARLY="five-clock-gauss-first-three-live"
LIVE="five-clock-gauss-complete"
FIN="eight-weight-literal-origin-finite-parameter-spectrum"


def legendre(n):
    return [(-1)**(n+j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]


def jacobi(n):
    a,b=legendre(n),legendre(n+1)
    c=[u+v for u,v in zip(a+[0],b)]
    assert c[0]==0 and all(not u%2 for u in c)
    return [u//2 for u in c[1:]]


def factors(direct):
    j=jacobi(7)
    if direct:
        from flint import nmod_poly
        p=29
        f,X=nmod_poly(j,p),nmod_poly([0,1],p)
        assert f.degree()==7
        assert X.pow_mod(p**7,f)==X
        assert (X.pow_mod(p,f)-X).gcd(f).degree()==0
        p=37
        f,X=nmod_poly(j,p),nmod_poly([0,1],p)
        parts=[X+16,X+17,nmod_poly([15,24,1],p),nmod_poly([20,13,33,1],p)]
        assert len(set(str(g) for g in parts))==4
        assert f==f[7]*parts[0]*parts[1]*parts[2]*parts[3]
        assert all(all(int(g(x)) for x in range(p)) for g in parts[2:])
    else:
        from sympy import Poly, symbols
        x=symbols("x")
        for p,want in ((29,[7]),(37,[1,1,2,3])):
            f=Poly.from_list(j[::-1],x,modulus=p)
            _,parts=f.factor_list()
            assert f.degree()==7 and all(m==1 for g,m in parts)
            assert sorted(g.degree() for g,m in parts)==want
    print("Radau J7: irreducible modulo 29; degrees 1,1,2,3 modulo 37.")


def checked_folders(here):
    roots=[Path(r) for r in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
    rows=(here/"PINNED.tsv").read_text().splitlines()
    assert rows[0]=="packet\tmanifest_sha256"
    folders={}
    for row in rows[1:]:
        name,pin=row.split("\t")
        folders[name]=next(root/name for root in roots if (root/name/"SHA256SUMS").is_file()
                          and sha256((root/name/"SHA256SUMS").read_bytes()).hexdigest()==pin)
    return folders


def configured(data,mode):
    # Retain the exact pinned arithmetic. Replace its node/line data and
    # restrict the role loops to the common representative.
    ev={"early":"ev","live":"value","mask":"val"}[mode]
    sc="sc" if mode=="early" else "scale"
    tail={"early":"\n    triples","live":"\n    nfirst","mask":"\n\n    all_first"}[mode]
    start=data.index("    leg")
    stop=data.index(tail,start)
    block=f"""    hull={jacobi(7)!r}
    j6={jacobi(6)!r}
    nodes=tuple(r for r in range(1,p) if {ev}(hull,r)==0)
    assert nodes=={ROOTS!r} and hull[0]%p and hull[-1]%p
    assert {sc}(hull,inv(hull[-1]))==prod([[-r,1] for r in nodes])
    v={{r:r*{ev}(j6,r)%p for r in nodes}}
    assert all(v.values())
    inside=nodes
    a0,t0,u0,d0,e0=nodes[:5]
"""
    data=data[:start]+block+data[stop:]
    if mode=="early":
        changes=(
            ("for a, t, u in permutations(nodes, 3):","for a, t, u in ((a0,t0,u0),):"),
            ("for d in nodes:","for d in (d0,):"),("for e in nodes:","for e in (e0,):"),
            ("(210, 840, 2520)","(1, 1, 1)"),
            ("{triples} triple calibrations; ","one early-dead triple; "),
            ("{fourth} nonzero fourth guards and full-degree cubics; ","unit fourth guards and full cubic; "),
            ("{fifth} fifth roles coprime ({reduced_constant} constant, {reduced_linear} linear).",
             "coprime fifth polynomial."))
    elif mode=="live":
        changes=(
            ("for first in combinations(nodes, 3):","for first in ((a0,t0,u0),):"),
            ("for d in nodes:","for d in (d0,):"),("for e in nodes:","for e in (e0,):"),
            ("(35, 140, 420, 1680)","(1, 1, 1, 4)"),
            ("{nfirst} prefix bases; {nfourth} fourth roles.","one all-live representative."),
            ("{nfifth} diagonal-pole exclusions; {nfifth} singular-cut exclusions; ",
             "Fourth pole and singular cases excluded; "),
            ("{ncompletion} completion exclusions; {nfifth} marked unit-ideal certificates.",
             "four fixed completions and the uncompleted fifth excluded."))
    else:
        changes=(
            ("for first in combinations(inside,3):","for first in ((a0,t0,u0),):"),
            ("for d in inside:","for d in (d0,):"),("for e in inside:","for e in (e0,):"),
            ("(35,140,420)","(1,1,1)"),
            ("{len(roots)} simple Gauss nodes and a unit v-scale {scales[0]}; 420 regular variable masked completion roles.",
             "regular variable masked completion excluded in the same representative."))
    for old,new in changes:
        assert data.count(old)==1,(mode,old)
        data=data.replace(old,new)
    ns={"__name__":"pinned_arithmetic"}
    exec(compile(data,mode,"exec"),ns)
    return ns["verify"]


def main(direct):
    here=Path(__file__).resolve().parent
    byname=checked_folders(here)
    factors(direct)
    read=lambda key,name="replay.py":(byname[PREFIX+key]/name).read_bytes()
    ns={"__name__":"spectrum_adapter"}
    exec(compile(read(FIN),FIN,"exec"),ns)
    base=(byname[ns["BASE_FOLDER"]]/"replay.py").read_bytes()
    assert sha256(base).hexdigest()==ns["BASE_SHA"]
    mask=ns["apply_extension"](base,read(FIN,"gauss-mask.diff"))
    assert sha256(mask).hexdigest()==ns["PATCHED_SHA"]
    inputs=(("early",read(EARLY)),("live",read(LIVE)),("mask",mask))
    for mode,data in inputs:
        configured(data.decode(),mode)(P0,direct)


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    main(bool(sys.argv[1:]))
