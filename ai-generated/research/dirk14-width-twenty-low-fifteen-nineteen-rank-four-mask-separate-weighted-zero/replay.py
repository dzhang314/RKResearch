#!/usr/bin/env python3
"""Reuse the fourth-obstruction engine on seven proper nodes beside a separate weighted zero."""
from hashlib import sha256
from math import comb
from os import environ, pathsep
from pathlib import Path
import sys


BASE="dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-fourth-obstruction"


def shifted(n):
    return [(-1)**(n+j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]


def jacobi(n):
    a,b=shifted(n),shifted(n+1)
    c=[u+v for u,v in zip(a+[0],b)]
    assert c[0]==0 and all(not u%2 for u in c)
    return [u//2 for u in c[1:]]


def configured(data):
    old="def verify(p,direct):"
    assert data.count(old)==1
    data=data.replace(old,"def verify(p,direct,case,theta):")
    start=data.index("    leg=")
    end=data.index("    count=0",start)
    panel=f"""    j7={jacobi(7)!r}
    j6={jacobi(6)!r}
    hull=[(u+theta*v)%p for u,v in zip(j7,j6+[0])]
    roots=tuple(r for r in range(1,p) if val(hull,r)==0)
    assert len(roots)==7 and hull[0] and hull[-1]
    monic=[1]
    for r in roots:
        monic=mul(monic,[-r,1])
    assert monic==[a*inv(hull[-1])%p for a in hull]
    assert (primitive(monic,1)==0)==(case=="Gauss degeneration")
    if case=="Gauss degeneration":
        assert monic==[a*inv({shifted(7)[-1]})%p for a in {shifted(7)!r}]
    if case=="Lobatto":
        assert 1 in roots
    v={{}}
    for r in roots:
        f=[0,1]
        for s in roots:
            if s!=r:
                f=mul(f,[-s,1])
        v[r]=inv(primitive(f,1))

"""
    data=data[:start]+panel+data[end:]
    changes=(
        ("assert count==1680","assert count==840"),
        ("8 simple Gauss nodes and both v-normalizations;","{case}, 7 simple proper nodes;"))
    for a,b in changes:
        assert data.count(a)==1
        data=data.replace(a,b)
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
    replay=configured(data.decode())
    for p in (3877,6709):
        replay(p,direct,"Gauss degeneration",7*pow(8,-1,p)%p)
    replay(77569,direct,"Radau",0)
    for p in (3203,4253):
        replay(p,direct,"Lobatto",-1)


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    main(bool(sys.argv[1:]))
