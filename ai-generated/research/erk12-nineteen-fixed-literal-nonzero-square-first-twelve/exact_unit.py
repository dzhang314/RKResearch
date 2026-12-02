from sympy import QQ,CRootOf,Poly,symbols
from sympy.polys.rings import ring

def check(K,x):
    S,X=ring('X',K)
    R,z,r=ring('X,r',K)
    D=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
    F=X*D
    GG,b=divmod(D,132*(X-x));assert not b
    Ap=X*(X-x)*F.diff(0)
    u,v,e=Ap.gcdex(GG)
    assert e==S.one and (u*Ap)%GG==S.one
    lift=lambda p:R.from_dict({(i,0):a for (i,),a in p.items()})
    liftR=lambda p:R.from_dict({(0,j):a for (j,),a in p.items()})
    G=lift(GG);ip=lift(u%GG)
    g=lambda w:sum(a*w**j for (j,),a in GG.items())
    qh,rem=divmod(g(z)-g(r),z-r);assert not rem
    Q3=-(qh*lift(D.diff(0)))%G
    H=z**2*(z-x)*Q3
    J=lambda p:R.from_dict({(i+1,j):a/K.convert(i+1) for (i,j),a in p.items()})
    fj=J(lift(F))
    H1=lambda H:J(H)-fj*liftR(J(H).evaluate(0,x)/fj.evaluate(0,x)[(0,)])
    f=lambda H,d=1:(d*H1(H)*ip)%G
    U=f(H,z-r)
    l=lambda k:U.ring.drop(0).from_dict({(j,):v for (i,j),v in U.items() if i==k})
    f2,f3=l(2),l(3)
    t=f2.ring.gens[0]
    assert (f2.degree(),f3.degree())==(3,2)
    assert f2.gcd(f3)==(t-1)**2
    at1=U.evaluate(1,K.one)
    Z=at1.ring.gens[0]
    assert at1==-g(K.one)*(Z-1)/2
    Hc=z**2*(z-x)*(lift(D.diff(0))%G)
    assert f(Hc)==-(z-1)/5
    print('exact',K,'degrees 3,2; gcd (r-1)^2; slopes -1/2 and -1/5 at raw unit')
q=symbols('q');G=66*q**4-132*q**3+84*q**2-18*q+1
assert Poly(G,q,domain=QQ).is_irreducible
K=QQ.algebraic_field(CRootOf(G,0))
check(QQ,QQ(1,2))
check(K,K.unit)
