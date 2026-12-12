#!/usr/bin/env python3
"""Projective-boundary adapter for the rank-four fourth-determinant census."""
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
import sys


BASE="dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-residue-seventeen"


def checked_base():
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
    return data.decode()


def configured(data):
    changes=(
        ("""    for pars in product(range(p),repeat=len(base)-1):
        h=[lead*(a+sum(t*b for t,b in zip(pars,bs)))%p for a,*bs in zip(*base)]
        assert h[-1]==1""",
         """    boundary=[(1,t) for t in range(p)]+[(0,1)]
    for pars in boundary:
        h=[sum(t*b for t,b in zip(pars,bs))%p for bs in zip(*base[1:])]
        while h[-1]==0:
            h.pop()
        scale=pow(h[-1],-1,p)
        h=[scale*a%p for a in h]
        assert h[-1]==1 and len(h) in (7,8)"""),
        ("        repeats+=len(roots)<8","        repeats+=len(roots)<len(h)-1"),
        ("                fs=[zero]*8","                fs=[zero]*(len(h)-1)"),
        ("                for j in range(6,-1,-1):","                for j in range(len(h)-3,-1,-1):"),
        ("    n=p**(len(base)-1)","    n=len(boundary)"),
        ("{n} coefficient residues;","{n} projective boundary residues;"))
    for a,b in changes:
        assert data.count(a)==1,a
        data=data.replace(a,b)
    ns={"__name__":"pinned_engine"}
    exec(compile(data,BASE,"exec"),ns)
    return ns["census"]


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    configured(checked_base())(17,False,bool(sys.argv[1:]))
