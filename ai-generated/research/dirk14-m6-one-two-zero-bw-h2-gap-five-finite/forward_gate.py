#!/usr/bin/env python3
"""Exact finite guard for five earlier exterior head rows."""
import ast
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from sys import argv

here=Path(__file__).resolve().parent
name="dirk14-m6-one-two-zero-bw-h2-gap-six-seven-forward-exit"
pin=dict(x.split("\t") for x in (here/"PINNED.tsv").read_text().splitlines()[1:])[name]
roots=(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
parent=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
            sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==pin)
src=ast.parse((parent/"forward_gate.py").read_text())
assert isinstance(src.body[-1],ast.For)
src.body=src.body[:-1]  # Import the pinned arithmetic helpers, not its unrelated census.
exec(compile(src,str(parent/"forward_gate.py"),"exec"))

def pieces(r,peeled):
    for v in range(r-3+int(peeled)):
        for k in range(r-2,5):
            yield v,k

def tables(rho,R,want_direct):
    T={t:I((0,)+hull(R),t) for t in R}
    assert all(red(x) for x in T.values())
    U=units(4)
    A={t:dict(zip(U,(t**a for a in range(4)))) for t in R}
    if want_direct:
        L=cards_direct(R)
        C={r:cards_direct(((0,) if r==5 else (0,rho))+R) for r in (5,6)}
    else:
        L={t:tuple(div(a,prod(t-s for s in R if s!=t)) for a in
                   hull(tuple(s for s in R if s!=t))) for t in R}
        C={}
        for r in (5,6):
            s0=hull((0,) if r==5 else (0,rho))
            C[r]={t:tuple(div(a,val(s0,t))
                          for a in pmul(s0,L[t])) for t in R}
    return T,U,A,L,C

def local_vectors(R,T,U,A,L,C,peeled):
    data=[]
    for r in (5,6):
        for v,k in pieces(r,peeled):
            g={}
            for s in R:
                w=tuple(T[s]*s**v*x for x in C[r][s])
                for a in U:
                    g[s,a]=sum(div(L[t][k]*A[t][a]*I(w,t),T[t]) for t in R)
            data.append(g)
    assert len(data)==(10 if peeled else 7)
    return data

def represented(R,U,A,rows,e,extra):
    terms=mons(4,e-4)
    idx={(s,a):i*len(terms)+j for i,s in enumerate(R) for j,a in enumerate(terms)}
    extra_rows=[]
    for s in R[:-1]:
        t0=R[-1]
        extra_rows.append({(t,a):(A[t][a] if t==s else -A[t][a] if t==t0 else 0)
                           for t in R for a in U})
    if extra:
        for s in R: extra_rows.append({(s,U[0]):1})   # A_*(0) times one formal generator.
    M=[]
    for g in rows+extra_rows:
        for b in mons(4,e-5):
            v=[0]*len(idx)
            for (s,a),x in g.items(): v[idx[s,plus(a,b)]]=x
            M.append(v)
    return rank1(M)-4*len(mons(4,e-5))

def expanded(R,U,A,T,L,C,e,peeled,xi):
    J={}
    for s in R:
        g={(0,0,0,0):prod(t-xi for t in R if t!=s) if peeled else 1}
        for t in R:
            if t!=s: g=expand(g,A[t])
        J[s]=g
    data=[]
    for r in (5,6):
        K=pieces(r,peeled)
        for v,k in K:
            P={a:tuple(sum(C[r][t][i]*T[t]*t**v*J[t].get(a,0) for t in R)
                       for i in range(r+1)) for a in mons(4,4)}
            read={t:expand(A[t],{a:div(I(g,t),T[t]) for a,g in P.items()}) for t in R}
            data.append({a:sum(L[t][k]*read[t].get(a,0) for t in R) for a in mons(4,5)})
    return data

def expanded_rank(e,rows,extra,J):
    M=[]
    idx={a:i for i,a in enumerate(mons(4,e))}
    for g in rows+(extra and [expand({(1,0,0,0):1},a) for a in J.values()] or []):
        for b in mons(4,e-5):
            v=[0]*len(idx)
            for a,x in g.items(): v[idx[plus(a,b)]]=x
            M.append(v)
    return rank2(M)

for p in (1237,1361,202751,202987):
    assert p>13 and 429%p and all(p%d for d in range(2,isqrt(p)+1))
    roots=tuple(t for t in range(p) if val(D,t)%p==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*a) for a in hull(roots))==tuple(a%p for a in D)
    for rho in roots:
        R=tuple(t for t in roots if t!=rho)
        T,U,A,L,C=tables(rho,R,direct)
        old=local_vectors(R,T,U,A,L,C,False)
        new=local_vectors(R,T,U,A,L,C,True)
        for s in R:
            for t in R:
                if t!=s:
                    M=[[g[s,a] for a in U] for g in old[:2]]+[
                        [A[v][a] for a in U] for v in (s,t)]
                    assert (rank2 if direct else rank1)(M)==4
        if not direct:
            v=[represented(R,U,A,old,7,False),represented(R,U,A,old,8,True)]
            for xi in (0,1):
                H=[{(s,a):g[s,a]*prod(t-xi for t in R if t!=s)
                    for s in R for a in U} for g in new]
                v.append(represented(R,U,A,old+H,7,False))
        else:
            O=expanded(R,U,A,T,L,C,7,False,0)
            J={}
            for s in R:
                J[s]={(0,0,0,0):1}
                for t in R:
                    if s!=t: J[s]=expand(J[s],A[t])
            v=[expanded_rank(7,O,False,J),expanded_rank(8,O,True,J)]
            for xi in (0,1):
                H=expanded(R,U,A,T,L,C,7,True,xi)
                v.append(expanded_rank(7,O+H,False,J))
        assert v==[45,95,55,55],(p,rho,v)
    print(p,"120 forbidden-profile guards; six base/prolongation/endpoint ranks 45/95/55/55")
