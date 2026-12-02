#!/usr/bin/env python3
"""Both exact fixed rank exits for the actual first-source pivot, j=5."""
import ast
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path

here=Path(__file__).resolve().parent
name="dirk14-m6-one-two-zero-bw-h2-gap-six-seven-forward-exit"
pin=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])[name]
roots=(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
parent=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
            sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==pin)
src=ast.parse((parent/"forward_gate.py").read_text())
assert isinstance(src.body[-1], ast.For)
src.body=src.body[:-1]
exec(compile(src,str(parent/"forward_gate.py"),"exec"))

def coefficients(rho,R,X,want_direct):
    U=units(4)
    T={t:I((0,)+hull(R),t) for t in X}
    assert all(red(x) for x in T.values())
    A={t:dict(zip(U,(t**h for h in range(4)))) for t in X}
    if want_direct:
        out=cards_direct(X)
        inc={r:cards_direct(((0,) if r==5 else (0,rho))+R) for r in (5,6)}
    else:
        def cards(S):
            return {t:tuple(div(a,prod(t-q for q in S if q!=t)) for a in
                             hull(tuple(q for q in S if q!=t))) for t in S}
        out=cards(X)
        inc={r:cards(((0,) if r==5 else (0,rho))+R) for r in (5,6)}
    return U,T,A,out,inc

def represented(rho,R,zero):
    X=R+(rho,) if zero else R
    U,T,A,out,inc=coefficients(rho,R,X,False)
    lin=[]
    for r in (5,6):
        for v in range(r-3):
            for k in range(r-2,len(X)):
                col={}
                for s in R:
                    P=tuple(x*T[s]*s**v for x in inc[r][s])
                    for a in U:
                        col[s,a]=sum(div(out[t][k]*I(P,t)*A[t][a],T[t])
                                     for t in X)%p
                lin.append(col)
    assert len(lin)==(12 if zero else 7)
    for s in R[:-1]:
        t0=R[-1]
        lin.append({(t,a):(A[t][a] if t==s else -A[t][a] if t==t0 else 0)
                    for t in R for a in U})

    terms=mons(4,3)
    idx={(s,a):i*len(terms)+k for i,s in enumerate(R) for k,a in enumerate(terms)}
    M=[]
    for g in lin:
        for m in mons(4,2):
            row=[0]*len(idx)
            for (s,a),v in g.items(): row[idx[s,plus(a,m)]]=v
            M.append(row)
    if not zero:
        for m in terms:
            row=[0]*len(idx)
            for s in R: row[idx[s,m]]=T[s]*inc[5][s][5]
            M.append(row)
    assert rank1(M)==len(idx)==100,(p,rho,zero)
    return 60

def expanded_matrix(rho,R,zero):
    X=R+(rho,) if zero else R
    U,T,A,out,inc=coefficients(rho,R,X,True)
    J={}
    for s in R:
        J[s]={(0,0,0,0):1}
        for t in R:
            if t!=s: J[s]=expand(J[s],A[t])
    terms4=mons(4,4)
    g=[]
    drop=None
    for r in (5,6):
        for v in range(r-3):
            P={a:tuple(sum(inc[r][s][k]*T[s]*s**v*J[s].get(a,0) for s in R)
                       for k in range(r+1)) for a in terms4}
            if (r,v)==(5,0): drop={a:P[a][5] for a in terms4}
            read={t:expand(A[t],{a:div(I(vv,t),T[t]) for a,vv in P.items()}) for t in X}
            for k in range(r-2,len(X)):
                g.append({a:sum(out[t][k]*read[t].get(a,0) for t in X) for a in mons(4,5)})
    assert len(g)==(12 if zero else 7) and drop is not None
    gs=[(z,2) for z in g]+([] if zero else [(drop,3)])
    terms7=mons(4,7)
    idx={a:k for k,a in enumerate(terms7)}
    M=[]
    for z,d in gs:
        for m in mons(4,d):
            row=[0]*len(idx)
            for a,v in z.items(): row[idx[plus(a,m)]]=v
            M.append(row)
    assert rank2(M)==60,(p,rho,zero)
    return 60

for p in (1237,1361,202751,202987):
    assert p>13 and 429%p and all(p%d for d in range(2,isqrt(p)+1))
    rr=tuple(t for t in range(p) if val(D,t)%p==0)
    assert len(rr)==6 and 0 not in rr and 1 not in rr
    assert tuple(red(429*a) for a in hull(rr))==tuple(a%p for a in D)
    out=[]
    for rho in rr:
        R=tuple(t for t in rr if t!=rho)
        out.append(tuple((expanded_matrix if direct else represented)(rho,R,b)
                         for b in (False,True)))
    assert out==[(60,60)]*6
    print(p,"six fixed rho: degree-seven ideal ranks with quintic drop / sixth sample",60,60)
