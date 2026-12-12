#!/usr/bin/env python3
"""Exact p727 screen of the stage-seven ghost P12 norm."""
from hashlib import sha256
from itertools import permutations
from json import loads
from os import environ,pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx

BASE="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-"
CMP=BASE+"comparison-norm"
QUARTIC=BASE+"one-exterior-dead-third-stage-seven-closed"
TERMINAL=BASE+"one-exterior-dead-third-terminal-live"
P=727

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
    if name!="replay.py":
        return loads(payload)
    ns={"__name__":"checked_parent"}
    exec(compile(payload,packet+"/"+name,"exec"),ns)
    return ns

def coeffs(poly):
    return list(map(int,poly.coeffs()))
def digest(cs):
    return sha256(",".join(map(str,cs)).encode()).hexdigest()

def interp(cmp,data,direct):
    degree,_,bounds,terms=data
    assert degree==12 and bounds==[7,6,11]
    assert bounds==[max(arr[i] for arr in [(a,b,degree-a-b) for a,b,c in terms]) for i in range(3)]
    assert cmp["J7"][-1]%P!=0
    apart=[[(j,c) for u,j,c in terms if u==i] for i in range(bounds[0]+1)]
    triples=list(permutations(range(7),3))
    def norm(t,rt,p,use_direct):
        total=1
        if use_direct:
            powers=[[a**i for i in range(degree+1)] for a in rt]
            for u,v,w in triples:
                a,b,r=powers[u],powers[v],powers[w]
                total*=sum(c*a[i]*b[j]*r[degree-i-j] for i,j,c in terms)
        else:
            for w,r in enumerate(rt):
                idx=[i for i in range(7) if i!=w]
                if r==0:
                    for i,j in permutations(idx,2):
                        total*=sum(c*rt[i]**u*rt[j]**v for u,v,c in terms if u+v==degree)
                    continue
                quot={i:rt[i]/r for i in idx}
                powers={i:[quot[i]**q for q in range(bounds[1]+1)] for i in idx}
                scale=r**degree
                for j in idx:
                    c=[sum(cc*powers[j][k] for k,cc in row) for row in apart]
                    for i in idx:
                        if i==j:continue
                        val=0
                        for a in c[::-1]: val=val*quot[i]+a
                        total*=scale*val
        return total,()
    cmp.update(norm=norm,DEGREE=720)
    values=cmp["prime_values"](P,direct)
    N=cmp["interpolate"](values,P,direct)
    assert N.degree()==720 and N[720]==483
    assert len(values)==P and all(N(i)==v for i,v in enumerate(values))
    assert N.gcd(N.derivative()).degree()==0
    lc,fac=N.factor()
    fs=[f for f,e in sorted(fac,key=lambda fe:(fe[0].degree(),coeffs(fe[0]))) if e==1]
    assert [f.degree() for f in fs]==[1,1,3,13,14,17,30,48,72,215,306]
    K=fmpz_mod_poly_ctx(P)
    prod=type(N)([int(lc)],P)
    for f in fs:
        assert K(coeffs(f)).is_irreducible()
        prod*=f
    assert prod==N
    print(f"p={P} degree 720 lc=483; 727 exact evaluations; coefficient sha256={digest(coeffs(N))}")
    return fs,terms

def check(cmp,old,fs,terms,direct):
    K=fmpz_mod_poly_ctx(P)
    for f in fs:
        F=fq_default_ctx(modulus=K(coeffs(f)),var="z",fq_type="FQ_NMOD")
        R=fq_default_poly_ctx(F); t=F.gen(); x=R.gen()
        W=R([c+t*d for c,d in zip(cmp["J7"],cmp["J6"]+[0])])
        assert W.degree()==7 and W[0]!=0 and W.gcd(W.derivative()).degree()==0,("bad hull",f.degree())
        if direct:
            L=W.gcd(x.pow_mod(P**f.degree(),W)-x)
            fac=L.factor()[1]
            assert all(q.degree()==1 and e==1 for q,e in fac)
        else:
            fac=W.factor()[1]
            assert all(e==1 for q,e in fac)
        lin=[-q[0]/q[1] for q,e in fac if q.degree()==1]
        role=[(a,b,r) for a,b,r in permutations(lin,3) if sum(c*a**i*b**j*r**(12-i-j) for i,j,c in terms)==0]
        assert len(role)==1,("bad role count",f.degree(),len(role))
        Q,L4=old["quartic"](R,*role[0],W,direct)
        if direct:
            u,v=Q,L4
            while not v.is_zero(): u,v=v,u%v
            assert u.degree()==0,("nonconstant gcd",f.degree(),u.degree())
        else:
            assert Q.gcd(L4).degree()==0,("nonconstant gcd",f.degree(),Q.gcd(L4).degree())
        print(f"factor degree {f.degree()}, modulus sha256={digest(coeffs(f))}: "
              f"{len(lin)} linear roots, one ordered role, fourth gcd 1")

if __name__=="__main__":
    assert argv[1:] in ([],["direct"])
    direct=bool(argv[1:])
    cmp,old,data=checked(CMP),checked(QUARTIC),checked(TERMINAL,"factors.json")
    fs,terms=interp(cmp,data[0],direct)
    check(cmp,old,fs,terms,direct)
    print("Every P12 factor field excludes the fourth proper label.")
