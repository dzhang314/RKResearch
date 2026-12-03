"""FLINT padded norm and exact original quotient checks."""
from math import lcm
import sympy as s
from sympy.polys.fields import field
from flint import fmpz_mpoly_ctx
from common import gates,F20,R3,GOLD,report

def main():
    K,x,w=field("x w",s.QQ)
    F,qs=gates(K,x,w,"projection")
    C=fmpz_mpoly_ctx.get(("x","w"),"lex")
    X,W=C.gens()
    def P(f):
        a=f.numer
        d=lcm(*(int(v.denominator) for v in a.values()))
        return C.from_dict({k:int(d*v) for k,v in a.items()})
    def exact(a,b):
        p,r=divmod(a,b)
        assert r.is_zero()
        return p
    F=exact(P(F),W**2*X**2*(X+1))
    assert F.degrees()==(14,8)
    ell=3*(X-1)**2*W-(7*X**2-19*X+7)
    G=[exact(P(q),ell) for q in qs]
    assert [tuple(map(int,p.degrees())) for p in G]==[(10,4),(11,4),(11,4)]
    Ns=[F.resultant(q,1) for q in G]
    gold=X**2-3*X+1; r3=X**3-4*X**2+6*X-5
    d=5*X**2-14*X+5; q=X**2-4*X+1
    target=r3*X**2*gold**3*d**3*(2*X-1)**4*(X-2)**5*(X**2-X+1)**6*(X+1)**10*q**24
    a=exact(Ns[0].gcd(Ns[1]).gcd(Ns[2]),target)
    assert not a.is_zero() and a.total_degree()==0
    f=sum(c*X**i for i,c in enumerate(F20))
    a=exact(F.resultant(ell,1),d*f*(X-2)**4*(2*X-1)**4)
    assert not a.is_zero() and a.total_degree()==0

    Xs,Ws=s.symbols("x w")
    def field0(cs):
        p=s.Poly(sum(c*Xs**i for i,c in enumerate(cs)),Xs,domain=s.QQ)
        assert p.is_irreducible
        return s.QQ.alg_field_from_poly(p,alias='a'),p.degree()
    rows=[]
    for cs in (GOLD,R3):
        K0,_=field0(cs)
        root=K0.unit
        def cv(F):
            out={}
            for (i,j),c in F.to_dict().items():
                i,j=int(i),int(j)
                out[(j,)]=out.get((j,),K0.zero)+int(c)*root**i
            return s.Poly.from_dict(out,Ws,domain=K0)
        h=cv(F)
        for p in G:
            h=s.gcd(h,cv(p)).monic()
        rows.append(h.degree())

    K0,degree=field0(F20)
    x=K0.unit
    w=(7*x*x-19*x+7)/(3*(x-1)**2)
    pol,guard=gates(K0,x,w,"f20")
    h=pol[0].gcd(pol[1]).gcd(pol[2]).monic()
    a=h.degree()
    while h.degree()>0:
        d=h.gcd(guard).monic()
        if d.degree()==0:
            break
        h=h.exquo(d)
    report(rows,(a,h.degree()),degree)

if __name__=="__main__":
    main()
