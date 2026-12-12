#!/usr/bin/env python3
"""Exact small eliminations for both one-exterior low-clock layouts."""
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
import sys

import sympy as s
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx

NORM="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm"
ROLES=tuple((i,j) for i in range(7) for j in range(7) if i!=j)
assert len(ROLES)==42


def source():
    here=Path(__file__).resolve().parent
    pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
    roots=tuple(Path(r).resolve() for r in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    sub=next(r/NORM for r in roots if (r/NORM/"SHA256SUMS").is_file() and
             sha256((r/NORM/"SHA256SUMS").read_bytes()).hexdigest()==pins[NORM])
    manifest=dict((n,h) for h,n in (entry.split(maxsplit=1)
                                    for entry in (sub/"SHA256SUMS").read_text().splitlines()))
    payload=(sub/"replay.py").read_bytes()
    assert sha256(payload).hexdigest()==manifest["replay.py"]
    ns={"__name__":"checked_comparison_norm"}
    exec(compile(payload,NORM+"/replay.py","exec"),ns)
    return ns


def signs(seq):
    return sum(a!=b for a,b in zip(seq,seq[1:]))


def eliminate():
    x,d,y,S,p=s.symbols("x d y S p")
    R=s.Rational
    Q0=x*(x*x-R(6,5)*x+R(3,10))
    Q=x*(x*x-S*x+p)
    P=20*y**4-120*y**3+276*y**2-280*y+105
    assert s.expand(P-20*(y-1)**2*(y-2)**2-(4*(y-1)-1)**2)==0

    E=-5*y*y+2*d*y+7*d*d+4*y-8*d
    L=s.cancel(4200*s.integrate(Q0*(x-1)*(x-d)*(x-y),(x,0,y))/y**3)
    assert s.expand(s.resultant(E,L,d)-21*y*y*(8*y-5)*P)==0
    print("Stage-5 live: resultant 21*y^2*(8*y-5)*positive quartic.")

    base=6*p-S*S
    d0=S*p/base
    delta=(y-1)/2
    J=s.integrate(Q,x)
    dj=s.integrate(J,(x,0,1))
    F=s.cancel(60*base*((1-d0)*Q.subs(x,1)*delta-s.integrate((x-d0)*Q,(x,0,1))))
    G=s.expand(120*(delta*J.subs(x,1)-dj))
    H=s.cancel(4200*base*s.integrate(Q*(x-d0)*(x-1)*(x-y),(x,0,y))/y**3)
    assert s.expand(G-(-20*S*y+30*S+30*p*y-50*p+15*y-21))==0
    ps=(20*S*y-30*S-15*y+21)/(10*(3*y-5))
    f=s.cancel(10*(3*y-5)**2*F.subs(p,ps)/(5*S-6))
    h=s.cancel(10*(3*y-5)**2*H.subs(p,ps))
    assert s.Poly(f,S,y).degree(S)==2 and s.Poly(h,S,y).degree(S)==3
    T=200*y**6-1400*y**5+4274*y**4-7269*y**3+7253*y**2-4032*y+980
    assert s.expand(s.resultant(f,h,S)-72900*(2*y-3)*(3*y-5)**3*(5*y-7)**7*P*T)==0
    st=[s.Poly(t,y) for t in s.sturm(T,y)]
    plus=[int(s.sign(t.LC())) for t in st]
    minus=[q*(-1)**t.degree() for q,t in zip(plus,st)]
    assert signs(plus)==signs(minus)==3
    print(f"Stage-6 live: sextic Sturm signs -inf {minus}, +inf {plus}; no real root.")

    # Special y=5/3 has no real exceptional solution at the F,G,H stage.
    assert s.expand(G.subs(y,R(5,3))+2*(5*S-6)/3)==0
    gs=s.gcd(F.subs({y:R(5,3),S:R(6,5)}),H.subs({y:R(5,3),S:R(6,5)}))
    assert not gs.has(p)
    # Nonzero rational candidates from the resultant.
    pair=[s.cancel(U0.subs(p,ps)) for U0 in (F,H)]
    for val,gcd in [(R(3,2),1),(R(7,5),S*S)]:
        q,h0=(s.cancel(U0.subs(y,val)) for U0 in pair)
        got=s.Poly(s.gcd(q,h0),S).monic().as_expr()
        assert got==gcd
    # S=6/5 off y=5/3: p=3/10 and d=1. The smaller hull
    # is tested with multipliers 1 and x, not the larger padded hull alone.
    assert s.cancel(ps.subs(S,R(6,5)))==R(3,10)
    assert d0.subs({S:R(6,5),p:R(3,10)})==1
    small=Q0*(x-1)*(x-y)
    u=s.integrate(small,(x,0,y))
    v=s.integrate(x*small,(x,0,y))
    assert s.Poly(s.gcd(u,v),y).monic().as_expr()==y**3
    print("Stage-6 live: exceptional denominator, both rational candidates, and smaller d=1 hull checked.")


def norm(roots):
    ans=1
    for i,j in ROLES:ans*=5*roots[i]-8*roots[j]
    return ans,()


def verify_field(ns,direct):
    ns["DEGREE"]=12
    ns["norm"]=lambda t,roots,p,mode:norm(roots)
    opts=set(range(13))
    for p,degrees in [(19,[2,10]),(29,[1,5,6])]:
        K=fmpz_mod_poly_ctx(p)
        vals=ns["prime_values"](p,direct)
        poly=ns["interpolate"](vals,p,direct)
        assert poly.degree()==12 and all(poly(t)==a for t,a in enumerate(vals))
        lead,fac=poly.factor()
        assert sorted((f.degree(),e) for f,e in fac)==[(d,1) for d in degrees]
        assert all(K([int(a) for a in f.coeffs()]).is_irreducible() for f,e in fac)
        possible={0}
        for deg in degrees:
            possible|={a+deg for a in possible}
        opts&=possible
        print(f"p={p}, simple irreducible-factor degrees={degrees}, lc={int(lead)}")
        if p!=19:continue
        U=K([2,18,1])
        assert U.is_irreducible()
        F=fq_default_ctx(modulus=U,var="u",fq_type="FQ_NMOD")
        R=fq_default_poly_ctx(F)
        t=12+4*F.gen()
        assert t*t+10*t+15==0 and t**19!=t
        P=R([int(a) for a in poly.coeffs()])
        assert P(t)==0 and P.derivative()(t)!=0
        W=R([a+t*b for a,b in zip(ns["J7"],ns["J6"]+[0])])
        assert W.degree()==7 and W[0]!=0 and W.gcd(W.derivative()).degree()==0
        shape=sorted(q.degree() for q,e in W.factor()[1])
        print(f"p=19, simple t=12+4u, u^2-u+2=0; W squarefree factor degrees={shape}")
    assert opts=={0,12}


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    eliminate()
    verify_field(source(),bool(sys.argv[1:]))
    print("Both one-exterior low-clock dead-second layouts excluded.")
