"""Exact all-field polynomial check for the extra truthful-interior reverse bank."""
from hashlib import sha256
from pathlib import Path
import json
import sys
import sympy as S
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"erk12-twenty-f8-r6-quartic"))
from eliminate import R as r, T as t, Y as y, Q, G4, G5

def main():
    v=y*(y-1)*(y-r)
    e=r*(3-5*r)/(2*(1-2*r))
    j=(3-5*r)/(5*(1-2*r))
    Z0=S.integrate(v*(y-j),(y,0,t))
    assert S.cancel(Z0-t*t*(t-1)**2*(t-e)/5)==0
    assert S.cancel(e-r-r*(r-1)/(2*(2*r-1)))==0
    assert S.cancel(e.subs(r,Q(2,5)))==1
    assert S.cancel(e.subs(r,Q(3,5)))==0
    mean=S.integrate(v,(y,0,1))
    assert S.expand(mean-(2*r-1)/12)==0
    J=S.integrate(v,(y,0,t))
    d=G4(e)/G5(e)-G4(r)/G5(r)
    eps=S.factor((r-e)/d)
    z=S.factor(r+eps*G4(r)/G5(r))
    N=lambda x:S.cancel((x-z)*G5(x)+eps*G4(x))
    assert N(e)==N(r)==0
    assert S.factor(N(t)/((t-r)*(t-e))).as_numer_denom()[1].free_symbols <= {r}
    paired=S.factor(G5(e)*N(Q(0))*mean-
        G5(Q(1))*(N(Q(0))+N(Q(1)))*J.subs(t,e))
    pn,pd=paired.as_numer_denom()
    P=S.Poly(S.cancel(pn/(r*r*(r-1)*(5*r-2)*(5*r-3))),r,domain=S.ZZ)
    assert P.degree()==20 and P.is_irreducible and P.primitive()[0]==1
    assert P.count_roots(-S.oo,S.oo)==6
    assert S.gcd(P.as_expr(),pd)==1
    d12=866250*r**12-5197500*r**11+13925100*r**10-21981750*r**9+22717791*r**8-16153164*r**7+8081230*r**6-2858466*r**5+707693*r**4-119384*r**3+13032*r**2-832*r+24
    assert S.cancel(pd/(3345408*(2*r-1)**5*d12))==1
    assert S.cancel(S.numer(S.factor(d))/(-22*r*(r-1)*d12))==1
    h=S.integrate(v*(y-e),(y,0,t))
    H=G5(e)*h-G5(t)*h.subs(t,e)
    A,ad=S.cancel(N(t)/(t-e)).as_numer_denom()
    B,bd=S.cancel(H/(t-e)).as_numer_denom()
    assert ad.free_symbols <= {r} and bd.free_symbols <= {r}
    assert S.gcd(P.as_expr(),ad*bd)==1
    assert S.Poly(A,r,t,domain=S.ZZ) and S.Poly(B,r,t,domain=S.ZZ)
    assert S.degree(A,t)==5 and S.degree(B,t)==4
    hv=sha256(json.dumps(list(map(str,P.all_coeffs())),separators=(",",":")).encode()).hexdigest()
    assert hv=="d1168ba92dd91589150fcd2558cc50f7e029e740ea8dc5b2f0a2fe89ba490e28"
    print("Exact irreducible degree-20 paired factor with six real roots:",hv)
    for p in list(S.primerange(101,500)):
        if int(P.LC())%p==0:
            continue
        p0=S.Poly(P.as_expr(),r,modulus=p)
        for a in range(p):
            if p0.eval(a):
                continue
            AA=S.Poly(A.subs(r,a),t,modulus=p)
            BB=S.Poly(B.subs(r,a),t,modulus=p)
            if (AA.degree(),BB.degree())!=(5,4):
                continue
            result=int(AA.resultant(BB))%p
            if result:
                assert AA.gcd(BB).degree()==0 and (p,a,result)==(107,51,87)
                print("Live-degree independent coprime-place (p,r,Res):",p,a,result)
                return
    raise AssertionError("No exact coprime place in the covered search")

if __name__=="__main__":
    main()
