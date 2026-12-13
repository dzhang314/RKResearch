"""Held phase 1 at exact t=1/2: only the literal old univariate support."""
from hashlib import sha256
from math import gcd
from pathlib import Path
import json
import resource
import sys

PINS = {
  "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales": {
    "SHA256SUMS": "7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9",
    "replay.py": "60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3",
    "README.md": "199430c37094a9c9af9e30693ebe641660bfeb3cd359e14c68eff63abcbf3e08"
  },
  "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-trace-zero-six-contact-fixed-61-selector": {
    "SHA256SUMS": "61a0c88aca24df84738407ab9bf0501358d4e15fd1160d3b3568ab829c00d3de",
    "README.md": "0aa6c4dfe9c81b0dbb91cd6453a13b38946a4186957441a9faf91e1568fc7f82"
  }
}
GEN = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales"
PRIME=61
DEG_CAP=160

class Open(Exception):
    pass

def need(x,s):
    if not x:
        raise Open(s)

def exact_bytes():
    out=None
    parent=Path(__file__).resolve().parent.parent
    for slug, fs in PINS.items():
        for name,want in fs.items():
            raw=(parent/slug/name).read_bytes()
            assert sha256(raw).hexdigest()==want
            if slug==GEN and name=="replay.py":
                out=raw.decode("utf-8")
    assert out is not None
    return out

def deg(a):
    return int(a.degrees()[0]) if a!=0 else -1

def coeff(a):
    q=a.to_dict()
    return [int(q.get((i,),0)) for i in range(deg(a)+1)]

def inspect(a):
    need(deg(a)<=DEG_CAP,"univariate intermediate degree cap")
    need(max((abs(c).bit_length() for c in coeff(a)),default=0)<=4096,
         "univariate intermediate coefficient bit cap")
    return a

def prod(a,b):
    need(a==0 or b==0 or deg(a)+deg(b)<=DEG_CAP,
         "univariate prospective product degree cap")
    return a*b

def specialize(s):
    cap="\nG=sqs[0].n.gcd(sqs[1].n)\n"
    assert s.count(cap)==1
    text=s.split(cap,1)[0]
    raw={}
    def inv(a):
        need(a!=0,"structurally vanishing literal scalar inverse")
        take=coeff(a)
        if deg(a)>0 or take[0]%PRIME==0:
            if take[-1]<0:
                take=[-v for v in take]
            raw.setdefault(tuple(take),a)
        need(len(raw)<=240,"inverse ledger size cap")
    def change(a,b):
        nonlocal text
        assert text.count(a)==1
        text=text.replace(a,b,1)
    change("C=fmpz_mpoly_ctx.get(('t','r'),'lex')\nt0,r0=C.gens()",
           "C=fmpz_mpoly_ctx.get(('r',),'lex')\nr0=C.gens()[0]")
    change("t=RF(t0);r=RF(r0);guard={}", "t=RF(1,2);r=RF(r0);guard={}")
    change("  n,d=PF(n),PF(d)\n  assert d!=0",
           "  n,d=inspect(PF(n)),inspect(PF(d))\n"
           "  need(d!=0,'structurally zero exact denominator')")
    change("return RF(self.n*v+b.n*u,self.d*v)",
           "return RF(prod(self.n,v)+prod(b.n,u),prod(self.d,v))")
    change("return RF((self.n//g)*(b.n//h),(self.d//h)*(b.d//g))",
           "return RF(prod(self.n//g,b.n//h),prod(self.d//h,b.d//g))")
    change("b=RF(b);return self*RF(b.d,b.n)",
           "b=RF(b);inv(b.n);return self*RF(b.d,b.n)")
    bad=("RR=(N*N-N*D*R0)%Tm\n"
         "U=(N*D*R1+L1*D*(P*D-m*N))%Tm\n"
         "V=(N*D*R2+L2*D*(P*D-m*N))%Tm")
    safe=("Zs=zeta*(x-2)+gamma/4\nNP=f*Zs+x*(x-1)*Q\n"
          "RR=(NP*NP-NP*Zs*R0)%Tm\n"
          "U=(NP*Zs*R1+L1*Zs*(P*Zs-m*NP))%Tm\n"
          "V=(NP*Zs*R2+L2*Zs*(P*Zs-m*NP))%Tm")
    assert "assert ss1/ds==k and ss2/ds==u" in s
    change(bad,safe)
    env={"need":need,"inv":inv,"inspect":inspect,"prod":prod}
    try:
        exec(compile(text,"exact original univariate midpoint prefix","exec"),env)
    except (AssertionError,ZeroDivisionError) as err:
        raise Open("literal exact midpoint prefix stopped on a degree/division guard") from err
    return env,raw

def audit():
    resource.setrlimit(resource.RLIMIT_CPU,(18,20))
    resource.setrlimit(resource.RLIMIT_AS,(768*1024**2,768*1024**2))
    q,inv=specialize(exact_bytes())
    assert q["B"]==0 and q["A"]==1
    RF=q["RF"]; x=q["x"]
    assert q["P"](RF(1))==q["m"](RF(1))==0
    assert q["H0"](x)==2-17*x+31*x*x-RF(33,2)*x**3
    C=q["C"]
    def prim(u):
        need(u!=0,"primitive normalization of zero")
        cs=coeff(u)
        content=gcd(*cs)
        if cs[-1]<0:
            content=-content
        return u//C.constant(content)
    def radical(u):
        d=C.from_dict({(i-1,):i*v for (i,),v in u.to_dict().items() if i>0})
        return prim(u//u.gcd(d))
    a,b=(v.n for v in q["sqs"])
    need(a!=0 or b!=0,"both literal old norms vanish identically")
    g0=prim(a.gcd(b))
    g=radical(g0)
    ledger=[]
    original=q["guard"]
    named={k:original[k].n for k in
           ("r","r2","h2","Q2","j","lead","pi","B10")}
    named["first-j1"]=q["sqrs"][0][1].n
    # Only named characteristic-zero nonzero premises are excluded by labels.
    for name,p in named.items():
        need(p!=0,"named true guard identically zero: "+name)
        fac=prim(g.gcd(p))
        if deg(fac)>0:
            g=prim(g//fac)
            ledger.append([name,coeff(fac)])
    zeros=[]
    # Keep all inverse-zero loci OPEN, whether or not present in the gcd.
    for cs,p in sorted(inv.items()):
        fac=prim(g.gcd(p))
        if deg(fac)>0:
            g=prim(g//fac)
            zeros.append([list(cs),coeff(fac)])
    record={
        "exact t":[1,2],"prime":PRIME,"literal norm degrees":[deg(a),deg(b)],
        "raw gcd degree":deg(g0),"removed named exact guard branches":ledger,
        "unresolved original scalar inverse polynomials":[list(cs) for cs in sorted(inv)],
        "inverse loci also removed from gcd, remain OPEN":zeros,
        "guarded exact r polynomial":coeff(g),
        "canonical F specialization equality asserted":False
    }
    if deg(g)>36:
        record["good place"]="OPEN: guarded exact necessary r degree exceeds 36"
    elif deg(g)>0:
        from flint import fmpz_mod_poly_ctx
        P=fmpz_mod_poly_ctx(PRIME)
        mod=P(coeff(g))
        if mod.degree()!=deg(g):
            record["good place"]="OPEN: literal r leader not a unit"
        else:
            mod=mod.monic()
            fac=mod.factor()[1]
            new=mod**0
            factors=[]
            for z,m in sorted(fac,key=lambda c:(c[0].degree(),tuple(map(int,c[0].coeffs())))):
                assert z.is_irreducible()
                new*=z**m
                lost_named=[name for name,v in named.items() if P(coeff(v))%z==0]
                lost_inverses=[i for i,cs in enumerate(sorted(inv)) if P(list(cs))%z==0]
                factors.append({"coefficients":list(map(int,z.coeffs())),"multiplicity":m,
                                "nonunit named":lost_named,"nonunit inverse indices":lost_inverses})
            assert new==mod
            record["good place"]="unit r leader; factors are necessary only"
            record["retained residue factors"]=factors
    else:
        record["good place"]="no root on the regular inverse locus; all separate loci retained"
    result=json.dumps(record,sort_keys=True)
    need(len(result)<=144000,"receipt size cap; no support result declared")
    print(result)
    print("PHASE 1 ONLY: no original physical rank/trace check at any retained r")

if __name__=="__main__":
    if len(sys.argv)!=1:
        raise SystemExit("one fixed exact scale; no arguments")
    try:
        audit()
    except Open as e:
        print("OPEN:",e)
