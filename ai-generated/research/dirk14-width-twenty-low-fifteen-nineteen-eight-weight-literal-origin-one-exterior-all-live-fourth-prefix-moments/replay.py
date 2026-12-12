#!/usr/bin/env python3
"""The two proper-clock moment obstructions have no common role."""
from hashlib import sha256
from itertools import combinations
from os import environ,pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx

BASE="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-"
CMP=BASE+"comparison-norm"
P=107

def checked(packet,name="replay.py"):
    here=Path(__file__).resolve().parent
    pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
    roots=tuple(Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    dep=next(p/packet for p in roots if (p/packet/"SHA256SUMS").is_file() and
             sha256((p/packet/"SHA256SUMS").read_bytes()).hexdigest()==pins[packet])
    manifest=dict((n,h) for h,n in (s.split(maxsplit=1)
                                    for s in (dep/"SHA256SUMS").read_text().splitlines()))
    payload=(dep/name).read_bytes()
    assert sha256(payload).hexdigest()==manifest[name]
    ns={"__name__":"checked_parent"}
    exec(compile(payload,packet+"/"+name,"exec"),ns)
    return ns

def coeffs(poly):
    return list(map(int,poly.coeffs()))
def digest(cs):
    return sha256(",".join(map(str,cs)).encode()).hexdigest()

def Kf(r,s,t):return 7*r*s-7*t-6*r*r
def Ef(r,s,t,u):return 10*u-5*r*t+3*r*r*s-2*r**3

def norm(t,roots,p,direct):
    total=1; count=0
    for i,r in enumerate(roots):
        for a,b,c in combinations([h for j,h in enumerate(roots) if j!=i],3):
            s=a+b+c; q=a*b+a*c+b*c
            total*=14*r*(s+r)-20*r*r-7*(q+r*s) if direct else Kf(r,s,q)
            count+=1
    assert count==140
    return total,()

def interp(cmp,direct):
    assert cmp["J7"][-1]%P!=0
    cmp.update(norm=norm,DEGREE=100)
    vals=cmp["prime_values"](P,direct)
    N=cmp["interpolate"](vals,P,direct)
    assert N.degree()==100 and N[100]==6
    assert all(N(t)==v for t,v in enumerate(vals))
    lc,fs=N.factor()
    fs=sorted(fs,key=lambda fe:(fe[0].degree(),coeffs(fe[0])))
    assert [(f.degree(),e) for f,e in fs]==[(1,3),(2,1),(10,1),(19,1),(66,1)]
    assert int(lc)==6
    K=fmpz_mod_poly_ctx(P)
    prod=type(N)([int(lc)],P)
    for f,e in fs:
        assert K(coeffs(f)).is_irreducible()
        prod*=f**e
    assert prod==N
    print(f"p={P}, degree 100 leader 6; all 107 evaluations; coefficient sha256={digest(coeffs(N))}")
    return fs

def check(cmp,fs,direct):
    from math import lcm
    K=fmpz_mod_poly_ctx(P)
    for f,exp in fs:
        F=fq_default_ctx(modulus=K(coeffs(f)),var="u",fq_type="FQ_NMOD")
        R=fq_default_poly_ctx(F); t=F.gen()
        W=R([a+t*b for a,b in zip(cmp["J7"],cmp["J6"]+[0])])
        assert W.degree()==7 and W[0]!=0 and W.gcd(W.derivative()).degree()==0
        ff=W.factor()[1]; types=sorted(q.degree() for q,e in ff)
        assert all(e==1 for q,e in ff)
        checked=0; zero=0
        if exp==1:
            # A stable triple is a union of irreducible W factors of total
            # degree three, disjoint from the distinguished endpoint.
            qn=[q/q.leading_coefficient() for q,e in ff]
            for l in qn:
                if l.degree()!=1:continue
                r=-l[0]
                rest=[q for q in qn if q!=l]
                masks=[ [q for i,q in enumerate(rest) if bit>>i&1]
                        for bit in range(1<<len(rest))] if direct else [
                          li for k in (1,2,3) for li in combinations(rest,k)]
                for choices in masks:
                    if sum(q.degree() for q in choices)!=3:continue
                    p=R([1])
                    for q in choices:p*=q
                    s,u,v=-p[2],p[1],-p[0]
                    checked+=1
                    if Kf(r,s,u)==0:
                        zero+=1
                        assert Ef(r,s,u,v)!=0,("simultaneous moment",f.degree())
        else:
            assert exp==3 and f.degree()==1 and t==-1
            # Repeated norm root, not a repeated hull root. Do not use
            # fixed roles here: enumerate *all* split-root triples.
            ext=fq_default_ctx(P,lcm(*types),var="u",fq_type="FQ_NMOD")
            R2=fq_default_poly_ctx(ext)
            rt=cmp["split"](R2,[a-b for a,b in zip(cmp["J7"],cmp["J6"]+[0])],False)
            for i,r in enumerate(rt):
                for a,b,c in combinations([h for j,h in enumerate(rt) if j!=i],3):
                    checked+=1
                    s=a+b+c; u=a*b+a*c+b*c; v=a*b*c
                    if Kf(r,s,u)==0:
                        zero+=1
                        assert Ef(r,s,u,v)!=0,("simultaneous moment",f.degree())
            assert checked==140
        assert zero==1
        print(f"degree {f.degree()} exponent {exp}, modulus sha256={digest(coeffs(f))}: "
              f"W degrees {types}, roles {checked}, one K zero, no E zero")

if __name__=="__main__":
    assert argv[1:] in ([],["direct"])
    direct=bool(argv[1:])
    cmp=checked(CMP)
    check(cmp,interp(cmp,direct),direct)
    print("The proper-role scalar moments cannot both vanish.")
