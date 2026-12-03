"""Exact integer FLINT norms, followed by original characteristic-zero fibres."""
import sympy as s
from flint import fmpz_mpoly_ctx
from common import gates, intpair, FIXED, FIBRES, check_fibres, report

def main():
    F, rs, Z, guards = gates(False)
    C=fmpz_mpoly_ctx.get(("x","w"),"lex")
    X,W=C.gens()
    def pair(f):
        return [C.from_dict(p) for p in intpair(f)]
    def quot(p,d):
        a,b=divmod(p,d)
        assert b.is_zero()
        return a
    F=quot(pair(F)[0],W**2*X**2*(X+1))
    G=[pair(v)[0] for v in guards]
    assert all(not v.is_zero() for v in G)
    assert tuple(map(int,F.degrees()))==(14,8)
    guard=X**0
    for v in G:guard*=v
    def cleared(p):
        a,b=pair(Z)
        coeff=[pair(v) for v in p]
        n=X-X
        tot=guard*b
        for _,B in coeff:tot*=B
        for i,(A,B) in enumerate(coeff):
            term=A*a**i*b**(2-i)
            for j,(_,H) in enumerate(coeff):
                if j!=i:term*=H
            n+=term
        while True:
            d=n.gcd(tot)
            if d.total_degree()==0:break
            n=quot(n,d)
        return n
    r6,rU=map(cleared,rs)
    assert [tuple(map(int,p.degrees())) for p in (r6,rU)]==[(53,32),(52,31)]
    n6,nU=F.resultant(r6,1), F.resultant(rU,1)
    assert (n6.total_degree(),nU.total_degree())==(845,824)
    def xpoly(cs):
        return sum(c*X**i for i,c in enumerate(cs))
    E=X**0
    for cs,e in FIXED:
        E*=xpoly(cs)**e
    for cs,e,_,_ in FIBRES:
        E*=xpoly(cs)**e
    g=n6.gcd(nU)
    h=quot(g,E)
    assert h.total_degree()==0 and not h.is_zero() and g.total_degree()==779
    rows=check_fibres([F.to_dict(),r6.to_dict(),rU.to_dict()],[p.to_dict() for p in G])
    report(rows)
if __name__=="__main__":
    main()
