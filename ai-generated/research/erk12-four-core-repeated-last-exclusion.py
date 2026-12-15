"""Exact later repeated receiver obstruction. No numerical specialized tableau."""
from sympy import CRootOf, GF, Matrix, QQ, Rational, symbols
from sympy.polys.rings import ring

p = 109
F = GF(p)
Y = symbols('Y')
quartic = 66*Y**4-132*Y**3+84*Y**2-18*Y+1
# 8*D5((1+x)/2)=x*(33x^4-30x^2+5); the quartic is Eisenstein at 5.
alpha = CRootOf(quartic, 0)
K4 = QQ.algebraic_field(alpha)
M = Matrix(5, 5, lambda i,j: Rational(1,(i+j+3)*(i+j+4))).inv()

def equations(K, y):
    R,z,r = ring('z,r',K)
    q = 6*r*r-15*r+10
    k = r**3*q
    def c(a): return K.convert(a)
    # V=(t-y)h with a common nonzero r(r-1)z^2 removed.
    m = [(j*(r**(j-1)-k)*z**j).exquo(r*(r-1)*z*z) for j in range(2,7)]
    v = [sum(c(M[i,j])*m[j] for j in range(5)) for i in range(5)]
    E0 = sum(v[i]*y**i for i in range(5))
    # h is the synthetic division quotient, used together with E0=0.
    h = [sum(v[i]*y**(i-j-1) for i in range(j+1,5)) for j in range(4)]
    T = [0,-1,20*z,-120*z**2,300*z**3,-330*z**4,132*z**5]
    nu = sum(i*T[i]*(r**(i-1)-k) for i in range(1,7))
    v0 = nu.exquo(r-1)
    D = (q+1)*v0+q*(r-1)**2
    S = (q+r)*v0+(1+r)*q*(r-1)**2
    P = r*q*(r-1)**2
    def J(a):
        return [R.zero]+[b*c(QQ(1,i+1)) for i,b in enumerate(a)]
    G = J([0,r*P,-(r*S+(1+r)*P),r*D+(1+r)*S+P,-((1+r)*D+S),D])
    H = [0,0,0,10*r,-(15*r+5),6*r+9,-4*R.one]
    def moment(a):
        # z^7 integral of (1-t) h(t) A(t/z).
        return sum(b*z**(7-i)*sum(h[j]*c(QQ(1,(i+j+1)*(i+j+2)))
                   for j in range(4)) for i,b in enumerate(a) if b)
    return R,z,r,(E0,moment(J(G)),moment(J(H)))

def certify(K, y, yp):
    R,z,r,polys = equations(K,y)
    E0,E1,E2 = polys
    assert [E.degree(z) for E in polys] == [4,12,7]
    assert [E.degree(r) for E in polys] == [3,10,4]
    assert [min(2*j-i for i,j in E.monoms()) for E in polys] == [0,-2,-2]
    q2 = 3*r*r-3*r-1
    guard = (r-2)*(2*r-1)*q2
    def coeff(E,i):
        return sum(a*r**j for (u,j),a in E.items() if u==i)
    for E in polys:
        assert not coeff(E,E.degree(z)).rem(r-2)
        assert not coeff(E,0).rem((2*r-1)*q2)
    # Sylvester bidegree bounds are 12*3+4*10=76, 7*3+4*4=37.
    # r=u^2,z=w/u: E0 and u^2*Ei integral in u, so the source
    # resultants contain r^20 and r^10, respectively.

    W,zz,rr = ring('z,r',F)
    yy = F(yp)
    def redq(c):
        c = QQ.convert(c)
        a,b = QQ.numer(c),QQ.denom(c)
        assert int(b) % p
        return F(int(a))/F(int(b))
    def redc(a):
        if K == QQ: return redq(a)
        c = F.zero
        for b in a.to_list(): c = c*yy+redq(b)
        return c
    def red(f):
        return W.from_dict({i:redc(a) for i,a in f.items()})
    E0p,E1p,E2p = map(red,polys)
    A = E0p.resultant(E1p)
    B = E0p.resultant(E2p)
    assert (A.degree(),B.degree()) == (76,37)
    rho = A.ring.gens[0]
    known = rho**10*(rho-2)*(2*rho-1)*(3*rho*rho-3*rho-1)
    assert A.gcd(B).monic() == known.monic()
    # The exact resultants therefore have no extra gcd factor:
    # both retain full degree, and the displayed common factor is
    # exact by the leading, constant, and weighted-degree guards.

    Z,w = ring('w',F)
    for f, roots, divide_by_z in (
        (r-2,[2],False),
        (2*r-1,[55],True),
        (q2,[14,96],True),
    ):
        vf = W.from_dict({i:redc(a) for i,a in f.items()})
        zeros = [i for i in range(p) if not sum(a*F(i)**j for (u,j),a in vf.items())]
        assert zeros == roots
        rems = [E.rem(f) for E in polys]
        if divide_by_z:
            rems = [E.exquo(z) for E in rems]
        assert rems[0].degree(z) == 3
        for a in roots:
            e0,e2 = [sum(c*F(a)**j*w**i for (i,j),c in red(E).items())
                     for E in (rems[0],rems[2])]
            assert e0.degree() == 3 and e0.gcd(e2).monic() == Z.one
    # At each residual root r, the leading coefficient of E0
    # (after any allowed z division) is a unit at the selected place.
    # Thus a common root z would be integral and reduce to a common
    # root of the last two polynomials, which the gcd checks exclude.

assert quartic.subs(Y,39) % p == 0 and quartic.diff(Y).subs(Y,39) % p != 0
assert K4.convert(alpha).to_list() == [QQ.one,QQ.zero]
certify(QQ,QQ(1,2),55)
certify(K4,K4.convert(alpha),39)
print('PASS: e=f proper receiver excluded at the midpoint and all four quartic nodes')
