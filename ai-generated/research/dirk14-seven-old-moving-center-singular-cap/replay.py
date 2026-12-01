"""Factor the true support augmented minors on the undivided fourth-contact locus."""
import sympy as S
from sympy.polys.rings import ring
from itertools import combinations
from functools import reduce



def singular():
    ax,rx=S.symbols("a r")
    F=S.QQ.frac_field("a","r")
    a,r=F.gens
    R,Y=ring("Y",F)
    zero=F.zero
    I=lambda f:sum((v/(2*i+1) for (i,),v in f.items()),zero)
    A=Y*(Y-1)*(Y-a)
    M=-I(A)
    j0=-(Y-1)**2*(2*Y+1-3*a)/12
    j1=-Y**3/7+(1+a)*Y**2/5-a*Y/3
    S0=A*(Y-r*r)
    S1=Y*(M-r*(j1-j0))
    x,y,z=[I(S0*Y**i) for i in (1,0,2)]
    d,e,f=[I(S1*Y**i) for i in (1,0,2)]
    minors=[u.numer.as_expr() for u in (x*e-y*d,y*f-z*e,z*d-x*f)]
    gb=S.groebner(minors,ax,rx,domain=S.QQ)
    fs=S.Poly(43512*rx**7-89859*rx**6+22028*rx**5+52941*rx**4-
              22632*rx**3-11697*rx**2+5508*rx+231,rx,domain=S.QQ)
    assert len(gb.polys)==2
    assert S.Poly(gb.polys[1].as_expr(),rx,domain=S.QQ).monic()==(
        fs*S.Poly(rx**2,rx,domain=S.QQ)).monic()
    assert gb.polys[0].degree(ax)==1 and gb.polys[0].LC()==1
    print("True undivided fourth augmented minors force the irreducible septic and one a(r).")
    return gb


def run():
    gb=singular()
    ax,rx=gb.gens
    ar=-gb.polys[0].as_expr().subs(ax,0)
    f=S.Poly(gb.polys[1].as_expr()/rx**2,rx,domain=S.QQ)
    assert f.degree()==7 and f.is_irreducible
    theta=S.CRootOf(f,0)
    K=S.QQ.algebraic_field(theta)
    rr=K.unit
    q=lambda u:K.from_sympy(u)
    aa=sum((q(j)*rr**int(i[0])for i,j in S.Poly(ar,rx,domain=S.QQ).terms()),K.zero)
    print("One affine quotient control remains over the entire degree-seven algebra.")
    L=K.poly_ring('b')
    b,=L.gens
    R,Y=ring("Y",L)
    B=L.convert(aa,K);R0=L.convert(rr,K)
    O,Z=L.one,L.zero
    I=lambda p:sum((v/(2*i+1)for (i,),v in p.items()),Z)
    A=Y*(Y-1)*(Y-B)
    m=-I(A)
    G0=-(Y-1)**2*(2*Y+1-3*B)/12
    G1=-Y**3/7+(1+B)*Y**2/5-B*Y/3
    S0=A*(Y-R0**2)
    S1=Y*(m-R0*(G1-G0))
    k=I(S0)
    assert k and not k.degree()
    c0=-(I(S0*Y**2)+b*I(S0*Y))/k.LC
    c1=b
    Q=Y**2+c1*Y+c0
    P=(Y-R0**2)*Q
    assert not I(S0*Q) and not I(S1*Q)
    s=R0**2-c1
    t=c0-R0**2*c1
    def mom(V):
        return I(V*Y**2)+(Y-s)*I(V*Y)+(Y**2-s*Y+t)*I(V)
    def col(f):return [(f%P).get((i,),Z)for i in range(3)]
    def det(A):
        return sum((A[0][i]*(A[1][j]*A[2][k]-A[1][k]*A[2][j])
                    for i,j,k in ((0,1,2),(1,2,0),(2,0,1))),Z)
    def dat(th):
        L0,L1,L2=[col(Y**i*th)for i in range(3)]
        d=det([L0,L1,L2])
        assert d
        return d, lambda p:det([L0,L1,col(p)])
    th=mom(A)
    D,F=dat(th)
    E,G=dat(Y*th)
    U00=G(-mom(Y*G0));U02=F(-mom(Y*G0))
    U10=G(m*mom(Y));U11=F(-mom(Y*G1));U12=F(m*mom(Y))
    K0=-I(P*G0)
    K1=m*I(P)
    P0=P.get((0,),Z)
    rows=[[U00*P0,Z,K0*E],[Z,U02,Z],[U10*D*P0,U11*E*P0,K1*D*E],[U11,U12,Z]]

    C0=[det([rows[i]for i in I0])for I0 in combinations(range(4),3)]
    assert [v.degree() for v in C0]==[6,3,6,4]
    Pq=reduce(lambda x,y:x.gcd(y),C0,Z)
    assert Pq.degree()==2
    d=D*E*P0
    H=Pq
    Gp=H.gcd(d)
    while Gp.degree()>0:
        H=H.exquo(Gp)
        Gp=H.gcd(d)
    assert H.degree()==0
    print("Four support augmented minors: degrees 6, 3, 6, 4; common degree 2.")
    print("The common degree-two factor is entirely a live denominator factor.")
    print("No order-twelve support solution in any guarded singular real branch.")

if __name__=="__main__":run()
