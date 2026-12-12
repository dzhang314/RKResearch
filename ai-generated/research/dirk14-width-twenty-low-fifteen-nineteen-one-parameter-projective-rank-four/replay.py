#!/usr/bin/env python3
"""Projective one-parameter screens for the rank-four separate zero and sparse-v repeat."""
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
import sys


PREFIX="dirk14-width-twenty-low-fifteen-nineteen-"
FOURTH=PREFIX+"rank-four-mask-residue-seventeen"
SPARSE=PREFIX+"nine-weights-repeated-proper-clock-sparse-v"


def sources():
    here=Path(__file__).resolve().parent
    pins={n:s for n,s in (line.split("\t") for line in
                         (here/"PINNED.tsv").read_text().splitlines()[1:])}
    roots=tuple(Path(p).resolve() for p in
                environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    files={}
    for key in (FOURTH,SPARSE):
        folder=next(r/key for r in roots if (r/key/"SHA256SUMS").is_file() and
                    sha256((r/key/"SHA256SUMS").read_bytes()).hexdigest()==pins[key])
        data=(folder/"replay.py").read_bytes()
        want=next(v for v,n in (line.split(maxsplit=1)
                                for line in (folder/"SHA256SUMS").read_text().splitlines())
                  if n=="replay.py")
        assert sha256(data).hexdigest()==want
        files[key]=data.decode()
    return files


def separate_engine(data):
    changes=(
        ("    base=[jac(n) for n in (8,7,6,5)] if weighted_zero else [leg(n) for n in (8,7,6)]",
         "    base=[jac(n) for n in (7,6)]"),
        ("    base=[a+[0]*(9-len(a)) for a in base]","    base=[a+[0]*(8-len(a)) for a in base]"),
        ("""    for pars in product(range(p),repeat=len(base)-1):
        h=[lead*(a+sum(t*b for t,b in zip(pars,bs)))%p for a,*bs in zip(*base)]
        assert h[-1]==1""",
         """    for t in range(p+1):
        pars=(t,)
        if t==p:
            cs=jac(6)
            h=[a*pow(cs[-1],-1,p)%p for a in cs]
        else:
            h=[lead*(a+t*b)%p for a,b in zip(*base)]
        assert h[-1]==1"""),
        ("        repeats+=len(roots)<8","        repeats+=len(roots)<len(h)-1"),
        ("                fs=[zero]*8","                fs=[zero]*(len(h)-1)"),
        ("                for j in range(6,-1,-1):","                for j in range(len(h)-3,-1,-1):"),
        ("            I=prim([zero]+fs if weighted_zero else fs)","            I=prim([zero]+fs)"),
        ("                v.append((r if weighted_zero else one)/I)","                v.append(one/I)"),
        ("    n=p**(len(base)-1)","    n=p+1"),
        ("{n} coefficient residues;","{n} separate-zero projective residues;"))
    for a,b in changes:
        assert data.count(a)==1,a
        data=data.replace(a,b)
    ns={"__name__":"checked_fourth"}
    exec(compile(data,FOURTH,"exec"),ns)
    return ns


def sparse_screen(p,ns,direct):
    from collections import Counter
    from itertools import combinations
    from math import lcm,prod
    from flint import fq_default_ctx,fq_default_poly_ctx,nmod_poly
    jac=ns["jac"]
    forms,denom,coeff,det=(ns[n] for n in ("forms","denom","coefficients","det"))
    J7=jac(7)
    J6=jac(6)
    contexts={}
    sig=sha256()
    counts=Counter()
    for t in range(p+1):
        h=J6 if t==p else [a+t*b for a,b in zip(J7,J6+[0])]
        sc=pow(h[-1],-1,p)
        h=[sc*a%p for a in h]
        f=nmod_poly(h,p)
        fs=f.factor()[1]
        assert prod(g**k for g,k in fs)==f
        d=lcm(*(g.degree() for g,k in fs))
        if d not in contexts:
            F=fq_default_ctx(p,d,"z",fq_type="FQ_NMOD")
            contexts[d]=F,fq_default_poly_ctx(F)
        F,R=contexts[d]
        P=R(h)
        ff=P.factor()[1]
        assert all(g.degree()==1 for g,k in ff) and prod(g**k for g,k in ff)==P
        roots=sorted((-g[0]/g[1] for g,k in ff if g[0]!=0),key=lambda r:tuple(r.to_list()))
        assert len(set(tuple(r.to_list()) for r in roots))==len(roots)
        found=None
        for tau in roots:
            for a,b in combinations([r for r in roots if r!=tau],2):
                for e in roots:
                    if e in (tau,a,b):
                        continue
                    xs=tuple(r/e for r in (tau,a,b))
                    A,H=forms(*xs)
                    if A==0 or H==0:
                        continue
                    if direct:
                        D=det(coeff(xs,lambda x:F(1)/x))
                        assert D!=0 and D*denom(*xs)+12*A*A*H==0
                    found=(tuple(tuple(r.to_list()) for r in (tau,a,b,e)), (e**11*A*H).to_list())
                    break
                if found is not None:
                    break
            if found is not None:
                break
        assert found is not None,(p,t)
        sig.update(repr((t,d,found)).encode()+b"\n")
        counts[d]+=1
    assert sum(counts.values())==p+1
    print(f"{p}: all {p+1} sparse-v projective residues pass; split degrees {sorted(counts.items())}.")
    print(f"{p}: sparse-v witness digest {sig.hexdigest()}.")


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    direct=bool(sys.argv[1:])
    src=sources()
    fourth=separate_engine(src[FOURTH])
    sparse={"__name__":"checked_sparse"}
    exec(compile(src[SPARSE],SPARSE,"exec"),sparse)
    for p in (17,19):
        fourth["census"](p,True,direct)
        sparse_screen(p,sparse,direct)
