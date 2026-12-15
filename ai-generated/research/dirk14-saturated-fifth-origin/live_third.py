#!/usr/bin/env python3
"""Exact arithmetic for the live-head third and early endpoint cuts."""
import sys
import sympy as s
from sympy.polys.agca.extensions import FiniteExtension as Extension
from sympy.polys.rings import ring


def lobatto(x, prime=None):
    p=s.diff(s.legendre(7,2*x-1),x)/56
    f=s.Poly(p,x,domain=s.QQ) if prime is None else s.Poly(p,x,modulus=prime)
    assert f.degree()==6 and f.is_irreducible
    return f


def finite_bank(K,f):
    """A degree-two/four quotient over the complete mod-103 clock field."""
    w=f.gens[0]
    wp=lambda p:s.Poly(p,w,domain=K)
    def const(p):return s.Poly.from_list([p],w,domain=K)
    f=f.mul_ground(f.rep.LC().inverse())
    def inv(a):
        f0,f1=f,a
        u,v=wp(0),wp(1)
        while not f1.is_zero:
            iv=f1.rep.LC().inverse()
            q,r=f0.div(f1.mul_ground(iv))
            f0,f1=f1,r
            u,v=v,(u-q*v.mul_ground(iv)).rem(f)
        if f0.degree()!=0:raise ValueError('nonunit')
        return u.mul_ground(f0.rep.LC().inverse())
    class Ael:
        def __init__(self,p):
            self.p=(p if isinstance(p,s.Poly) else const(K.convert(p))).rem(f)
        def __add__(self,b):return Ael(self.p+Ael.of(b).p)
        __radd__=__add__
        def __neg__(self):return Ael(-self.p)
        def __sub__(self,b):return self+-Ael.of(b)
        def __rsub__(self,b):return Ael.of(b)+-self
        def __mul__(self,b):return Ael(self.p*Ael.of(b).p)
        __rmul__=__mul__
        def __truediv__(self,b):return Ael(self.p*inv(Ael.of(b).p))
        def __bool__(self):return not self.p.is_zero
        @staticmethod
        def of(b):return b if isinstance(b,Ael) else Ael(b)
    def trim(a):
        a=list(a)
        while a and not a[-1]:a.pop()
        return a
    def ad(a,b):
        c=[Ael(0)]*max(len(a),len(b))
        for z in (a,b):
            for i,r in enumerate(z):c[i]=c[i]+r
        return trim(c)
    def sc(a,b):return trim([h*b for h in a])
    def ml(a,b):
        c=[Ael(0)]*(len(a)+len(b)-1)
        for i,y in enumerate(a):
            for j,z in enumerate(b):c[i+j]=c[i+j]+y*z
        return trim(c)
    def rm(a,b):
        a=trim(a)
        while len(a)>=len(b):a=ad(a,[Ael(0)]*(len(a)-len(b))+sc(b,-a[-1]))
        return a
    def ev(a,b):
        z=Ael(0)
        for c in reversed(a):z=z*b+c
        return z
    def JJ(a):return [Ael(0)]+[z/(i+1) for i,z in enumerate(a)]
    return Ael,inv,ad,sc,ml,rm,ev,JJ


def cleared_repeat_head(F, P, V, R, d, g, xi, lp, rm, ml, ev):
    """Clear P(d) R(d) in the true quadratic head fit at a clock repeat."""
    u, v = rm(F, R)
    S, T = -R[1], R[0]
    norm = u*u+S*u*v+T*v*v
    q0 = rm(ml([(u+S*v)/norm, -v/norm], V), R)
    ud = ev(P, d)
    return (ud*ev(R, d)*(ev(q0, g)-xi*lp) +
            (ev(V, d)-ud*ev(q0, d))*ev(R, g))


def repeat_g():
    x,w,g,k=s.symbols('x w g k')
    K=Extension(lobatto(g,103)); G=K.generator
    wp=lambda p:s.Poly(p,w,domain=K)
    def denstrip(e):
        return s.Poly(s.cancel(e),k,w,g,domain=s.QQ).clear_denoms()[1].as_expr()
    T=w*w/(6-w)
    R0=x*x-w*x+T
    F0=s.integrate(x*R0,x); p40=x*(x-1)*R0
    P0=F0+k*p40; J=lambda p:s.integrate(p,x)
    j2=denstrip(s.cancel((6-w)*J(J(P0))/x**3).subs(x,g))
    j3=denstrip(s.cancel((6-w)*J(J(J(P0)))/x**4).subs(x,g))
    A,B=wp(j2.coeff(k)),wp(j2.coeff(k,0))
    C,E=wp(j3.coeff(k)),wp(j3.coeff(k,0))
    f=A*E-B*C
    assert f.degree()==4
    Ael,inv,ad,sc,ml,rm,ev,JJ=finite_bank(K,f)
    ss=Ael(wp(w)); kk=Ael(-B)/Ael(A); gg=Ael(G)
    T0=ss*ss/(6-ss); r=[T0,-ss,Ael(1)]
    X=[Ael(0),Ael(1)]; p3=ml(X,r); F=JJ(p3); p4=ml([Ael(-1),Ael(1)],p3); P=ad(F,sc(p4,kk))
    D1=(kk-1)*ss-10*kk*(2*ss-3)-12*kk*(kk-1)*(ss-2)
    D0=10*kk*(2*ss-3)-2*kk*(kk-1)*(15-9*ss)
    dd=-D0/D1
    V=JJ(ml([-dd,Ael(1)],p4))
    Lp=gg-1+(kk-1)*(6*(ss-2)*gg+15-9*ss)/(5*(2*ss-3))
    xi=-10*(2*ss-3)*Lp/D1
    assert inv(cleared_repeat_head(F,P,V,r,dd,gg,xi,Lp,rm,ml,ev).p)


def repeat_ab():
    w,g=s.symbols('w g')  # g denotes the old repeated clock in this check
    K=Extension(lobatto(g,103)); G=K.generator
    wp=lambda p:s.Poly(p,w,domain=K)
    f=wp((g+1)*w*w-g*(6+g)*w+6*g*g)
    assert f.degree()==2
    Ael,inv,ad,sc,ml,rm,ev,JJ=finite_bank(K,f)
    ss=Ael(wp(w)); gg=Ael(G); T0=ss*ss/(6-ss)
    r=[T0,-ss,Ael(1)]; X=[Ael(0),Ael(1)]
    p3=ml(X,r); F=JJ(p3); p4=ml([Ael(-1),Ael(1)],p3)
    # k-polynomial for each scalar primitive recovered by integrating F and p4 separately.
    def scalar_p(i):
        power=[Ael(0)]*i
        return [ev(JJ(power+v),gg) for v in (F,p4)]
    J0,J1,J2=(scalar_p(i) for i in range(3))
    V0,V1,V2=(ev(JJ([Ael(0)]*i+p4),gg) for i in range(3))
    D1=[-ss, ss-10*(2*ss-3)+12*(ss-2), -12*(ss-2)]
    D0=[Ael(0),10*(2*ss-3)+2*(15-9*ss),-2*(15-9*ss)]
    M0=ad(ml(J0,J2),sc(ml(J1,J1),-1))
    M1=ad(ml(J0,ad(sc(D1,V2),sc(D0,V1))),sc(ml(J1,ad(sc(D1,V1),sc(D0,V0))),-1))
    a,b,c=(M0+[Ael(0)]*3)[2],(M0+[Ael(0)]*3)[1],(M0+[Ael(0)]*3)[0]
    def proxy(h):
        v,u,e,d=(h+[Ael(0)]*4)[:4]
        aa=a*a
        U=d*(b*b-a*c)-e*a*b+u*aa
        V=d*b*c-e*a*c+v*aa
        return a*V*V-b*U*V+c*U*U
    assert inv(proxy(M1).p)


def gcdp(f,h):
    while not h.is_zero:
        h=h.mul_ground(h.rep.LC().inverse())
        f,h=h,f.rem(h)
    return f if f.is_zero else f.mul_ground(f.rep.LC().inverse())


def repeat_d():
    x,w,d,k=s.symbols("x w d k")
    D=lobatto(d)
    K=Extension(D); DD=K.generator
    p=lambda f:s.Poly(f,k,domain=K)
    def cc(v):return s.Poly.from_list([K.convert(v)],k,domain=K)
    D1=(k-1)*w-10*k*(2*w-3)-12*k*(k-1)*(w-2)
    D0=10*k*(2*w-3)-2*k*(k-1)*(15-9*w)
    eq=s.expand(d*D1+D0)
    A,N=p(eq.coeff(w)),-p(eq.subs(w,0))
    assert gcdp(A,N).degree()==0
    L=6*A-N
    den=A*L
    SS=N*L; TT=N*N
    # Scalar polynomial coefficients ascending in x, cleared by den
    Z=p(0)
    p3=[Z,TT,-SS,den]
    J=lambda f:[Z]+[v.mul_ground(K.convert(s.Rational(1,i+1))) for i,v in enumerate(f)]
    def add(a,b):
        return [((a[i] if i<len(a) else Z)+(b[i] if i<len(b) else Z)) for i in range(max(len(a),len(b)))]
    def scale(a,c):return [v*c for v in a]
    def shift(a):return [Z]+a
    def Jd(a):
        y=Z
        for u in reversed(J(a)):y=y.mul_ground(DD)+u
        return y
    F=J(p3)
    p4=add(shift(p3),scale(p3,p(-1)))
    P=add(F,scale(p4,p(k)))
    v5=add(shift(p4),scale(p4,cc(-DD)))
    J0,J1,J2=(Jd(f) for f in (P,shift(P),shift(shift(P))))
    V0,V1=Jd(v5),Jd(shift(v5))
    M0=J0*J2-J1*J1
    M1=J0*V1-J1*V0
    D1A=p(s.expand(D1).coeff(w))*N+p(D1.subs(w,0))*A
    M2=D1A*V0+2*(5*(2*N-3*A)*(J1-J0)+(p(k-1))*(6*(N-2*A)*J1+(15*A-9*N)*J0))
    G=gcdp(gcdp(M0,M1),M2)
    assert G.degree()==0


def generic():
    A,w,k=ring('w,k',s.ZZ)
    D=6-w
    T=w*w+w*D
    Z2=3*(w-2)*k+w
    Z=(4*k+1)*Z2
    N=2*k*(w+3*(3*w-5)*k)
    # Ascending coefficients, cleared by nonzero constants/guards:
    # j=60D*JP/x^2; v=60DZ*Jv5/x^2; u=1260D*J[x^2P]/x^2;
    # y=120D*J[xP]/x^2.
    j=[-30*k*w*w,10*w*w+20*k*T,-5*w*D-15*k*(w+1)*D,3*(4*k+1)*D]
    v=[30*N*w*w,-20*(Z*w*w+N*T),15*(Z*T+N*D*(w+1)),
       -12*D*(Z*(w+1)+N),10*D*Z]
    u=[A.zero,A.zero,-315*k*w*w,126*w*w+252*k*T,
       -70*w*D-210*k*(w+1)*D,45*(4*k+1)*D]
    y=[A.zero,-40*k*w*w,15*w*w+30*k*T,-8*w*D-24*k*(w+1)*D,5*(4*k+1)*D]

    def prem(f):
        f=f[:]
        for i in range(len(f)-1,2,-1):
            t=f[i]
            f=[q*j[3] for q in f]
            for m in range(4):
                f[i-3+m]-=t*j[m]
        return f[:3]

    def det(f,g,h):
        return sum(f[i]*(g[(i+1)%3]*h[(i+2)%3]-g[(i+2)%3]*h[(i+1)%3])
                   for i in range(3))

    common=k**2*(4*k+1)**6*Z2*(6*w*k+w-6*k)**2*w**6*(w-6)**7
    gamma=3*(w-2)*k+7*w-9
    assert det(prem(v),prem([A.zero]+v),prem(u))==1458000*common*gamma**2
    assert det(prem(y),prem([A.zero]+y),prem(u))==364500*common


def singular(endpoint_is_b=False):
    x,b=s.symbols('x b')
    K=s.QQ.frac_field(b)
    p=lambda f:s.Poly(f,x,domain=K)
    X=p(x)
    D=b*b-4*b+1
    c=-b*(b+1)/D
    p3=p(x*(x-1)*(x-b)); F=p3.integrate()
    p4=p(x-c)*p3
    m=6*(b-1)**2/(5*(b-2)*(2*b-1))
    t=-b*(b+1)*(3*b*b-7*b+3)/(2*(b-1)**2*D)
    L=p(m*(x-t))
    eta=s.Rational(1,5)-m/4
    A=5*b**3-6*b*b+4*b-1
    C=5*b**3-28*b*b+18*b-3
    J=b**3-14*b*b+8*b-1
    k=s.cancel(1+(c-1)/L.eval(1))
    k0=s.cancel(k+s.Rational(1,4))
    P=F+p4.mul_ground(k)
    LP=X-p(c)+L.mul_ground(k-1)
    sl=s.cancel((k-1)*eta-k*LP.nth(1))
    d=s.cancel(k*LP.nth(0)/sl)
    U=s.cancel(P.eval(d))
    eq=lambda u,v:s.cancel(u-v)==0
    assert LP.eval(1)==0
    assert eq(L.eval(1),3*A/(5*(2*b-1)*D))
    assert eq(k,-(5*b-2)*D/(3*A))
    assert eq(sl,(3*b-1)*D*J/(6*(b-2)*A**2))
    assert eq(d-c,b*(b-1)*(b+1)*(2*b-1)*C/((3*b-1)*D*J))
    assert eq(U,-2*b**3*(b-2)*(b+1)**2*(2*b-1)*(5*b-2)**3*(b*b-3*b+1)*
              (b*b+2*b-1)*A/(3*(3*b-1)**4*J**3))
    v=p(x-d)*p4
    r2=c if endpoint_is_b else b
    Pi=p((x-1)*(x-r2))
    hull=X*X*Pi*p(x-d)
    JP=P.integrate()

    dd=K.convert(d)
    def ev(P,t):
        return P.rep.eval(K.convert(t))
    f1,f2,ud,rdd=ev(F,1),ev(F,r2),ev(P,dd),ev(Pi,dd)
    def fit(I):
        q,r=ev(I,1)/f1,ev(I,r2)/f2
        A0=p(1).mul_ground(q)+p(x-1).mul_ground((r-q)/(K.convert(r2)-1))
        return A0+Pi.mul_ground((ev(I,dd)/ud-ev(A0,dd))/rdd)
    I0=(v-(X*P).mul_ground(1/k0)).integrate()
    H=(fit(I0)*JP-LP*I0).exquo(hull)
    Jmod=JP.exquo(X*X).rem(H)
    terms=[]
    for f in (X*X*P,X*v):
        I=f.integrate()
        W=(LP*I-JP*fit(I)).exquo(hull).rem(H)
        num=(W.rep.nth(1)*Jmod.rep.nth(0)-W.rep.nth(0)*Jmod.rep.nth(1)).numer
        terms.append(s.Poly(num.as_expr(),b,domain=s.QQ))
    gcd=s.gcd(*terms).monic()
    guard_product=b**4*(b-1)*(b+1)**3*(2*b-1)**2*(3*b-1)*(5*b-2)*(b*b+2*b-1)*C**2
    if endpoint_is_b:
        Pstar=5*b*b-14*b+5
        assert eq(F.eval(c),c*c*b*(b-2)*(2*b-1)*Pstar/(12*D*D))
        guard_product *= (b*b-3*b+1)*Pstar
    assert gcd==s.Poly(guard_product,b,domain=s.QQ).monic()



def resonant():
    x, k = s.symbols("x k")
    R = x*x-x+s.Rational(1, 5)
    J = lambda p: s.integrate(s.expand(p), x)
    F, p4 = J(x*R), x*(x-1)*R
    P, L = F+k*p4, 6*(x-1)/5
    ell = (6*k-1)/5
    assert lobatto(x).rem(s.Poly(R, x)) == s.Poly(s.Rational(11, 125), x)
    assert F.subs(x, 1) == s.Rational(1, 60)
    assert s.expand(J(p4)-L*F+x*p4/10) == 0
    assert [J(p).subs(x, 1) for p in (p4, x*p4, F, x*F, x*x*p4)] == [
        0, 0, 0, 0, -s.Rational(1, 2100)]
    assert s.expand(J(P)-ell*(x-1)*F+(k-1)*x*p4/10) == 0
    assert s.expand(-(k-1)/10-k*ell-(4*k+1)*(1-3*k)/10) == 0
    assert s.cancel(J(J(P))/x**3-(x-1)**2*(4*k*(x-1)+x)/120) == 0
    A = 10*x*x-28*x+21
    assert s.cancel((J(J(J(P)))/x**4).subs(k,-x/(4*(x-1)))-x*A/(50400*(x-1))) == 0
    assert s.discriminant(A, x) == -56


def nested_bank(p, x):
    """Cleared anchored second and third ideal primitives of a quartic."""
    J = lambda f: s.integrate(s.expand(f), x)
    J2 = J(J(p))
    return s.cancel(60*J2/x**3), s.cancel(840*J(J2)/x**4)


def early_pair_polys():
    b, x = s.symbols("b x")
    D, A = b*b-4*b+1, 5*b**3-6*b*b+4*b-1
    p3 = x*(x-1)*(x-b)
    dp4 = p3*(D*x+b*(b+1))
    J = lambda p: s.integrate(s.expand(p), x)
    return b, x, D, A, J(p3), dp4, J


def early_second():
    b, x, _, A, F, dp4, J = early_pair_polys()
    assert s.cancel(J(dp4).subs(x, 1)/F.subs(x, 1)-3*A/(5*(2*b-1))) == 0
    assert s.cancel(J(x*dp4).subs(x, 1)-(2*b-1)*(2*b*b-2*b+1)/30) == 0
    P2, P3 = (s.Poly(P, x, b, domain=s.ZZ) for P in nested_bank(dp4, x))
    res = s.resultant(P2.as_expr(), P3.as_expr(), x)
    A11, res11 = (s.Poly(P, b, modulus=11) for P in (A, res))
    assert A11.is_irreducible
    assert res11.rem(A11) == s.Poly(-4*b*b-4*b-3, b, modulus=11)
    assert s.gcd(A11, res11).degree() == 0


def second_between():
    b, x, D, A, F, dp4, J = early_pair_polys()
    C = b**3-14*b*b+8*b-1
    c = -b*(b+1)/D
    L1 = s.cancel(J(dp4).subs(x, 1)/(D*F.subs(x, 1)))
    assert s.cancel(1+(c-1)/L1+(5*b-2)*D/(3*A)) == 0
    T = s.expand(12*A*F-4*(5*b-2)*dp4)
    assert T.coeff(x, 4) == s.expand(-5*C)
    U, V = J(T), J(x*T)
    assert s.expand(U.subs(x, 1)) == 0
    assert s.expand(30*V.subs(x, 1)-(25*b**4-19*b**3+10*b*b-5*b+1)) == 0
    R = s.Poly(s.prem(s.cancel(V/x**2), s.cancel(U/(x*x*(x-1))), x), x)
    assert R.degree() == 1
    assert s.Poly(s.gcd(R.nth(0), R.nth(1)), b).monic() == s.Poly(b*b*C, b).monic()
    P2, P3 = (s.Poly(P, x, b, domain=s.ZZ) for P in nested_bank(T, x))
    res = s.Poly(s.resultant(P2.as_expr(), P3.as_expr(), b), x)
    assert res.degree() == 19 and s.gcd(res, lobatto(x)).degree() == 0


def delayed_repeat_g():
    b, x, D, _, F, dp4, _ = early_pair_polys()
    g = s.Symbol('g')
    A2, A3 = (f.subs(x, g) for f in nested_bank(dp4, x))
    B2, B3 = (s.cancel(k*f.subs(x, g)/g)
              for k, f in zip((2, 3), nested_bank(F, x)))
    f = s.Poly(2*A2*B3-3*B2*A3, b)
    assert f.degree() == 4
    assert s.expand(f.LC()+7*(3*g*g-10*g+15)) == 0
    K = Extension(lobatto(g, 103))
    bp = lambda p: s.Poly(p, b, domain=K)
    Ael, inv, ad, sc, ml, rm, ev, JJ = finite_bank(K, bp(f.as_expr()))
    a, bb, D0, gg, b0 = (Ael(bp(p)) for p in (A2, B2, D, g, b))
    X = (b0-2)*(2*b0-1)
    Y = b0*(b0+1)
    Z = 3*b0*b0-7*b0+3
    k = -D0*gg*bb/(2*a)
    c = -Y/D0
    m = 6*(b0-1)*(b0-1)/(5*X)
    eta = D0/(10*X)
    Lp = lambda t: t-c+(k-1)*(m*t+3*Y*Z/(5*X*D0))
    Ast = (k-1)*eta-k*(1+(k-1)*m)
    d = k*Lp(Ael(0))/Ast
    xi = -Lp(gg)/Ast
    one = Ael(1)
    p3 = [Ael(0), b0, -(1+b0), one]
    p4 = ml([-c, one], p3)
    F = JJ(p3)
    P = ad(F, sc(p4, k))
    V = JJ(ml([-d, one], p4))
    R = ml([-b0, one], [-c, one])
    assert inv(cleared_repeat_head(F,P,V,R,d,gg,xi,Lp(gg),rm,ml,ev).p)


if __name__=='__main__':
    branch=sys.argv[1]
    {'repeat-ab':repeat_ab, 'repeat-d':repeat_d, 'repeat-g':repeat_g,
     'generic':generic, 'singular':singular, 'resonant':resonant,
     'early-second':early_second, 'second-between':second_between,
     'delayed-repeat-g':delayed_repeat_g,
     'early-off-endpoint-singular':lambda:singular(endpoint_is_b=True)}[branch]()
    label = 'Origin endpoint arithmetic:' if branch in {'early-second', 'second-between', 'delayed-repeat-g', 'early-off-endpoint-singular'} else 'Live-head third closure:'
    print(label,branch,'PASS')
