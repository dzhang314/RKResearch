#!/usr/bin/env python3
"""Fixed nine-node Radau and Lobatto tests through the pinned fourth obstruction."""
from hashlib import sha256
from math import comb, prod
from os import environ,pathsep
from pathlib import Path
import sys


BASE="dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-fourth-obstruction"


def leg(n):
    return [(-1)**(n+j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]


def jac(n):
    a,b=leg(n),leg(n+1)
    c=[u+v for u,v in zip(a+[0],b)]
    assert c[0]==0 and all(not u%2 for u in c)
    return [u//2 for u in c[1:]]


def lobatto():
    d=[k*v for k,v in enumerate(leg(8)) if k]
    return [a-b for a,b in zip([0]+d,d+[0])]


def factor_patterns(direct):
    parts={
        41:([38,38,18,15,23,9,5,3,1],),
        43:([30,1],[14,8,1],[18,21,12,38,21,1]),
        53:([46,1],[17,19,50,49,47,33,9,1])}
    desired={41:(8,),43:(1,2,5),53:(1,7)}
    for p in (41,43,53):
        if direct:
            from flint import nmod_poly
            f=nmod_poly(jac(8),p)
            X=nmod_poly([0,1],p)
            fs=tuple(nmod_poly(g,p) for g in parts[p])
            assert f==prod(fs)*f[8] and len(set(map(str,fs)))==len(fs)
            got=tuple(sorted(g.degree() for g in fs))
            for g in fs:
                n=g.degree()
                if n==1:
                    continue
                assert X.pow_mod(p**n,g)==X
                exp=4 if n==8 else 1
                assert (X.pow_mod(p**exp,g)-X).gcd(g).degree()==0
        else:
            from sympy import Poly,symbols
            X=symbols("X")
            f=Poly.from_list(jac(8)[::-1],X,modulus=p)
            _,fs=f.factor_list()
            assert all(m==1 for _,m in fs)
            got=tuple(sorted(g.degree() for g,_ in fs))
        assert got==desired[p],(p,got)
    print("Radau-nine factor degrees: 41 (8), 43 (1,2,5), 53 (1,7).")


def configured(data):
    expect="def verify(p,direct):"
    assert data.count(expect)==1
    data=data.replace(expect,"def verify(p,direct,case):")
    start,end=data.index("    leg="),data.index("    count=0")
    assert 0<start<end
    panel=f"""    hull=({jac(8)!r} if case=="Radau" else {lobatto()!r})
    roots=tuple(r for r in range(1,p) if val(hull,r)==0)
    assert len(roots)==(4 if case=="Radau" else 8) and hull[0]%p and hull[-1]%p
    monic=[c*inv(hull[-1])%p for c in hull]
    if direct:
        from flint import nmod_poly
        p0=nmod_poly(monic,p)
        assert p0.gcd(p0.derivative()).degree()==0
    else:
        from sympy import Poly,symbols
        X=symbols("X")
        p1=Poly.from_list(monic[::-1],X,modulus=p)
        assert p1.gcd(p1.diff()).degree()==0
    v={{}}
    for r in roots:
        if direct:
            q,rem=divmod(p0,nmod_poly([-r,1],p))
            assert not rem
            f=list(map(int,q.coeffs()))
        else:
            f=[0]*8
            f[-1]=1
            for j in range(6,-1,-1):
                f[j]=(monic[j+1]+r*f[j+1])%p
            assert (monic[0]+r*f[0])%p==0
        assert f[-1]==1 and mul(f,[-r,1])==monic
        v[r]=r*inv(primitive([0]+f,1))%p
        assert v[r]

"""
    data=data[:start]+panel+data[end:]
    changes=(
        ("assert count==1680","assert count==(24 if case=='Radau' else 1680)"),
        ("8 simple Gauss nodes and both v-normalizations;", "{case}, {len(roots)} simple linear roots;"))
    for old,new in changes:
        assert data.count(old)==1,old
        data=data.replace(old,new)
    ns={"__name__":"checked_base"}
    exec(compile(data,BASE,"exec"),ns)
    return ns["verify"]


def main(direct):
    here=Path(__file__).resolve().parent
    pin={n:s for n,s in (line.split("\t") for line in
                        (here/"PINNED.tsv").read_text().splitlines()[1:])}[BASE]
    roots=tuple(Path(p).resolve() for p in
                environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    folder=next(r/BASE for r in roots if (r/BASE/"SHA256SUMS").is_file() and
                sha256((r/BASE/"SHA256SUMS").read_bytes()).hexdigest()==pin)
    data=(folder/"replay.py").read_bytes()
    want=next(v for v,n in (line.split(maxsplit=1)
                            for line in (folder/"SHA256SUMS").read_text().splitlines())
              if n=="replay.py")
    assert sha256(data).hexdigest()==want
    factor_patterns(direct)
    replay=configured(data.decode())
    for p in (241,431):
        replay(p,direct,"Radau")
    for p in (1033,1249):
        replay(p,direct,"Lobatto")


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    main(bool(sys.argv[1:]))
