from field_gamma import *
from structural_guess import candidates,at_place
def certificate(front):
    W,H,L,K=ordinal(front)
    n,l,den=exact((H,L,W))
    assert n.degrees()[2]==1290 and l.degrees()[2]==20
    assert all(v%1031 for v in den)
    A9,B6,Z7,Cp=[monic(tofield(Q)) for Q in candidates(front)]
    assert [q.degrees()[2] for q in (A9,B6,Z7,Cp)]==[9,6,7,4]
    D=mul(mul(gf**57,power(Cp,20)),mul(power(Z7,20),mul(power(A9,5),power(B6,3))))
    assert D.degrees()[2]==340
    G=mm(liftf(n),mul(power(monic(liftf(l)),34),D),logs=True)
    assert G is not None and G.degrees()[2]==270
    L0=mm(tofield(coeff(W,3,3)),power(A9,2))
    assert L0 is not None
    print(front,'exact degree610 = source gamma57, contacts80, lost140, beta2^5 45, early zeros18, retained270',flush=True)
    for tt in (279,752):
        p=1031;u=316
        tab,modtab,Ps,X=at_place(front,p,tt,u)
        d0,g0=fp(D,p,tt,u),fp(G,p,tt,u)
        assert d0.degree()==340 and g0.degree()==270 and not X%d0
        a=Ps[0]
        P=d0*g0
        assert P*pow(int(P.leading_coefficient()),-1,p)==a*pow(int(a.leading_coefficient()),-1,p)
        for Q0 in Ps:g0=g0.gcd(Q0)
        assert g0.degree()==198
    return G

if __name__=='__main__':
    t0=monotonic()
    for f in ('star','arithmetic'):certificate(f)
    print('full exact two-front factor replays',monotonic()-t0,flush=True)
