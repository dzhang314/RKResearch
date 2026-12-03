"""Independent Python-ground signed subresultants and original fibres."""
from os import environ
environ["SYMPY_GROUND_TYPES"]="python"
from math import lcm
import sympy as s
from sympy.polys.fields import field
from sympy.polys.rings import ring
from common import gates,F20,R3,GOLD,report

def main():
    K,x,w=field("x w",s.QQ)
    f,qs=gates(K,x,w,"projection")
    P,W,X=ring("w x",s.ZZ)
    def to_Z(a):
        r=a.numer
        d=lcm(*(int(v.denominator) for v in r.values()))
        return P.from_dict({(j,i):int(d*c) for (i,j),c in r.items()})
    F=to_Z(f).exquo(W**2*X**2*(X+1))
    T=3*(X-1)**2*W-(7*X**2-19*X+7)
    A=[to_Z(q).exquo(T) for q in qs]
    assert [tuple(reversed(q.degrees())) for q in A]==[(10,4),(11,4),(11,4)]
    norms=[F.resultant(g) for g in A]
    a=norms[0].ring.gens[0]
    q=a*a-4*a+1
    d=5*a*a-14*a+5
    t=a**3-4*a*a+6*a-5
    g=a*a-3*a+1
    lhs=norms[0].gcd(norms[1]).gcd(norms[2])
    rhs=t*a*a*g**3*d**3*(2*a-1)**4*(a-2)**5*(a*a-a+1)**6*(a+1)**10*q**24
    assert lhs.exquo(rhs).degree()==0
    u=F.resultant(T)
    p=sum(c*a**i for i,c in enumerate(F20))
    assert u.exquo(p*d*(a-2)**4*(2*a-1)**4).degree()==0

    xx,ww=s.symbols("a w")
    def make(n):
        p=s.Poly(sum(c*xx**i for i,c in enumerate(n)),xx,domain=s.QQ)
        assert p.is_irreducible
        return s.QQ.alg_field_from_poly(p,alias="u"),p.degree()
    out=[]
    for coef in (GOLD,R3):
        E,_=make(coef)
        a=E.unit
        def pol(f):
            p={}
            for (i,j),c in f.items():
                p[(i,)]=p.get((i,),E.zero)+E.convert(c)*a**j
            return s.Poly.from_dict(p,ww,domain=E)
        q=pol(F)
        for x in A:
            q=s.gcd(q,pol(x)).monic()
        out.append(q.degree())
    E,d=make(F20)
    a=E.unit
    b=(7*a*a-19*a+7)/(3*(a-1)**2)
    ps,guards=gates(E,a,b,"f20")
    v=ps[0]
    for p in ps[1:]:
        v=v.gcd(p).monic()
    deg=v.degree()
    while v.degree()>0:
        w=v.gcd(guards).monic()
        if w.degree()==0:
            break
        v=v.exquo(w)
    report(out,(deg,v.degree()),d)

if __name__=="__main__":
    main()
