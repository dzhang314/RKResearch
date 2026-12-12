#!/usr/bin/env python3
"""All roots of the stage-seven S norm fail the fourth-debut quartic."""
from hashlib import sha256
from itertools import permutations
from os import environ, pathsep
from pathlib import Path
import sys

from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from sympy import Poly,symbols

BASE="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-"
CMP=BASE+"comparison-norm"
POLY=BASE+"one-exterior-dead-third-late-ghost-norm"
P=397

def source(packet):
    here=Path(__file__).resolve().parent
    pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
    roots=tuple(Path(r).resolve() for r in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    dep=next(r/packet for r in roots if (r/packet/"SHA256SUMS").is_file() and
             sha256((r/packet/"SHA256SUMS").read_bytes()).hexdigest()==pins[packet])
    manifest=dict((name,digest) for digest,name in
                  (line.split(maxsplit=1) for line in (dep/"SHA256SUMS").read_text().splitlines()))
    payload=(dep/"replay.py").read_bytes()
    assert sha256(payload).hexdigest()==manifest["replay.py"]
    ns={"__name__":"checked_source"}
    exec(compile(payload,packet+"/replay.py","exec"),ns)
    return ns

def coeffs(f):
    return tuple(map(int,f.coeffs()))

def digest(values):
    return sha256(",".join(map(str,values)).encode()).hexdigest()

def norm_factors(cmp,poly,direct):
    a,b=symbols("a b")
    PP=Poly(poly["diagonal"](a,b),a,b)
    M=[(int(c),i,j,7-i-j) for (i,j),c in PP.terms()]
    assert tuple(max(q[j] for q in M) for j in range(1,4))==(4,3,6)
    assert cmp["J7"][-1]%P!=0
    roles=list(permutations(range(7),3))
    def norm(t,rt,p,use_direct):
        powers=[[x**i for i in range(8)] for x in rt]
        total=1
        for i,j,k in roles:
            if use_direct or rt[k]==0:
                a,b,r=powers[i],powers[j],powers[k]
                value=sum(c*a[u]*b[v]*r[w] for c,u,v,w in M)
            else:
                value=poly["diagonal"](rt[i]/rt[k],rt[j]/rt[k])*powers[k][7]
            total*=value
        return total,()
    cmp.update(norm=norm,DEGREE=390)
    # Independent finite differences and finite field power sums.
    y=cmp["prime_values"](P,direct)
    N=cmp["interpolate"](y,P,direct)
    assert N.degree()==390 and N[390]==46
    assert len(y)==P and all(N(t)==v for t,v in enumerate(y))
    lead,fs=N.factor()
    E=sorted(fs,key=lambda q:(q[0].degree(),coeffs(q[0])))
    assert [(f.degree(),e) for f,e in E]==[(d,1) for d in [2,2,3,7,9,140,227]]
    assert N.gcd(N.derivative()).degree()==0 and int(lead)==46
    test=type(N)([int(lead)],P)
    K=fmpz_mod_poly_ctx(P)
    for f,e in E:
        assert f[0]!=0 and K(list(coeffs(f))).is_irreducible()
        test*=f
    assert test==N
    print(f"p={P} full degree 390 lc=46; 397 exact evaluations; coefficient sha256={digest(coeffs(N))}")
    return [f for f,e in E],M

def quartic(R,A,B,r,W,direct):
    x=R.gen()
    a,b=A/r,B/r
    assert 0 not in (a,b) and 1 not in (a,b) and a!=b
    G=x*(x-a)*(x-b)
    def J(poly,t=1):
        return sum(c*t**(i+1)/(i+1) for i,c in enumerate(poly.coeffs()))
    n=[J(x**j*G) for j in range(4)]
    R0=n[1]*n[3]-n[2]**2-(n[0]*n[3]-n[1]*n[2])*x+(n[0]*n[2]-n[1]**2)*x*x
    assert J(G*R0)==J(x*G*R0)==0
    ha,hb=[J(G*R0,t) for t in (a,b)]
    assert ha!=0 and hb!=0
    W0=x*(x-1); V=(x-a)*(x-b); Z=W0**2
    I=[]
    for s,t,h in [(a,b,ha),(b,a,hb)]:
        K=Z*(x-t)**2
        u=K(s)
        assert u!=0
        I.append((h/u)*K*(1-(K.derivative()(s)/u)*(x-s)))
    K=Z*V
    ka,kb=K.derivative()(a),K.derivative()(b)
    assert ka!=0 and kb!=0
    L=(((b-x)*(-ha/ka))+((x-a)*(-hb/kb)))/(b-a)
    I0=K*L
    q=[s.derivative() for s in I]
    U=[(b-x)/(b-a),(x-a)/(b-a)]
    def wedge(v,w):return v[0]*w[1]-v[1]*w[0]
    if direct:
        f=[v//(W0*V) for v in q]
        g=[v//Z for v in I]
        assert [v*W0*V for v in f]==q and [v*Z for v in g]==I
        d0=wedge(f,U); x0=wedge(g,U); n0=wedge(f,g)
        Q,rem=divmod(x0*(I0.derivative()*d0+Z*n0)-W0*V**2*L*d0**2,W0**2*V**2)
    else:
        D=wedge(q,U); X=wedge(I,U); N=wedge(q,I)
        Q,rem=divmod(X*(I0.derivative()*D+N)-I0*D**2,W0**5*V**3)
    assert rem.is_zero() and Q.degree()==4
    wn=R([c*r**i for i,c in enumerate(W.coeffs())])
    L4,rem=divmod(wn,V*(x-1))
    assert rem.is_zero() and L4.degree()==4
    return Q,L4

def verify_factors(fs,M,cmp,direct):
    K=fmpz_mod_poly_ctx(P)
    for f in fs:
        F=fq_default_ctx(modulus=K(list(coeffs(f))),var="u",fq_type="FQ_NMOD")
        R=fq_default_poly_ctx(F)
        t=F.gen()
        W=R([c+t*d for c,d in zip(cmp["J7"],cmp["J6"]+[0])])
        assert W.degree()==7 and W[0]!=0 and W.gcd(W.derivative()).degree()==0
        if direct:
            x=R.gen()
            L=W.gcd(x.pow_mod(P**f.degree(),W)-x)
            fac=L.factor()[1]
            assert all(q.degree()==1 and e==1 for q,e in fac)
        else:
            fac=W.factor()[1]
            assert all(e==1 for q,e in fac)
        lin=[-q[0]/q[1] for q,e in fac if q.degree()==1]
        good=[(a,b,r) for a,b,r in permutations(lin,3)
              if sum(c*a**i*b**j*r**k for c,i,j,k in M)==0]
        assert len(good)==1
        Q,L4=quartic(R,*good[0],W,direct)
        if direct:
            # Euclidean recursion in the fixed factor field.
            p,q=Q,L4
            while not q.is_zero(): p,q=q,p%q
            assert p.degree()==0
        else:
            assert Q.gcd(L4).degree()==0
        print(f"factor degree {f.degree()}, modulus sha256={digest(coeffs(f))}: "
              f"{len(lin)} linear roots, 1 ordered S role, quartic gcd 1")

if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    direct=bool(sys.argv[1:])
    cmp,poly=source(CMP),source(POLY)
    fs,M=norm_factors(cmp,poly,direct)
    verify_factors(fs,M,cmp,direct)
    print("All seven residue fields exclude the actual fourth proper label.")
