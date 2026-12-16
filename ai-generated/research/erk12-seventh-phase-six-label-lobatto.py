"""Exact split-place checks for the rank-sixteen six-label Lobatto case."""
from sympy import symbols, Poly
from itertools import permutations
from math import prod

p=181
x=symbols('x')
def D(t): return 132*t**5-330*t**4+300*t**3-120*t*t+20*t-1
rt=[i for i in range(p) if D(i)%p==0]
assert rt==[52,81,91,101,130]
def P(f): return Poly(f,x,modulus=p)
def F(r,t): return -24*t**5+(30*r+45)*t**4-(60*r+20)*t**3+30*r*t*t
def H(r,t): return -4*t**6+(6*r+9)*t**5-(15*r+5)*t**4+10*r*t**3
def derivative(a,b,c,d):
    return 2*(a-b)*(a-c)*(a-d)+2*a*(a-c)*(a-d)+a*(a-b)*(2*a-c-d)
def secant(a,b,c,d):
    return b*(6*b*b-15*a*b+10*a*a)*(c-a)*(d-a)+a**3*(c-b)*(d-b)
def cyc(a,b,c):
    def f(t): return -24*t**3+(30*b+45*a)*t*t-(60*a*b+20*a*a)*t+30*a*a*b
    return f(a)*(b-c)**2+f(b)*(a-c)**2+f(c)*(a-b)**2
assert prod(secant(*v) for v in permutations(rt,4))%p==108
assert prod(cyc(*v) for v in permutations(rt,3))%p==145
assert prod(2*c-a for a,c in permutations(rt,2))%p==10
assert prod(15*b-7*c for b,c in permutations(rt,2))%p==175
for b,c,d in permutations(rt,3):
    f=P(derivative(x,b,c,d))
    assert f.degree()==3 and f.gcd(P(secant(x,b,c,d))).degree()==0
for a,c,d in permutations(rt,3):
    f=P(derivative(x,a,c,d))
    assert f.degree()==3 and f.gcd(P(secant(a,x,c,d))).degree()==0
for v,w in permutations(rt,2):
    q=P(3*x*x-2*(v+w)*x+v*w)
    assert all(q.gcd(P(z)).degree()==0 for z in (cyc(x,v,w),cyc(v,x,w),cyc(v,w,x)))
def det(rows):
    a,b,c=rows
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
for first_unknown,expected in ((True,3),(False,5)):
    vals=[]
    for a,b,d in permutations(rt,3):
        # If first is unknown, a on this line is the proper third clock.
        scale=2*a if first_unknown else a
        inv=pow(scale,-1,p)
        rr=b*inv%p
        ss=pow(2,-1,p)
        dd=d*inv%p
        reads=[rr,ss,dd] if first_unknown else [1,rr,dd]
        vals.append(det([[F(rr,t),t*F(rr,t),H(rr,t)] for t in reads]))
    assert prod(vals)%p==expected
print('PASS: both local-marker statuses and all first-four branches')


def two_escape_five_critical():
    """Extra first-five checks for the exact-five two-escape proper pole."""
    from sympy import Rational, cancel, expand, factor, rem, resultant

    a,r,u,w=symbols('a r u w')
    L=18*r**3-39*r**2+25*r-3
    assert Poly(L,r,modulus=13).is_irreducible
    assert L.subs(r,Rational(7,30))==Rational(352,375)
    t=(1,r,Rational(1,2))
    assert factor(det([[F(r,y),y*F(r,y),H(r,y)] for y in t])
                  +5*r**3*(r-1)*(2*r-1)*L/16)==0
    R=108*r**4-324*r**3+279*r**2-18*r-5
    assert factor(resultant(F(r,x)/x**2,H(r,x)/x**3,x)+200*r*R)==0
    assert rem(R,L,r)==-66*r**2+125*r-20

    def F0(t): return t*D(t)
    def k(r): return r**3*(6*r*r-15*r+10)
    assert factor(F(Rational(7,30),x)+x*x*(2*x-1)**2*(6*x-7))==0
    r0=7*pow(30,-1,p)%p
    assert prod(3*d-7*c for c,d in permutations(rt,2))%p==38
    assert prod((F0(2*r0*c)*(2*c-d)-k(r0)*F0(2*c)*(2*r0*c-d))%p
                for c,d in permutations(rt,2))%p==97

    def N(t): return t*(24*t*t-45*t*a+20*a*a)
    def den(t): return 30*a*(t-a)**2
    def C(u,w):
        return (20*a**4-45*(u+w)*a**3+(24*u*u+94*u*w+24*w*w)*a*a
                -48*u*w*(u+w)*a+24*u*u*w*w)
    assert expand(N(u)*den(w)-N(w)*den(u)-30*a*(u-w)*C(u,w))==0
    assert C(u,w).subs(a,0)==24*u*u*w*w
    assert factor(C(u,w).subs(a,u)+u**3*(u-w))==0
    gamma=30*r-7
    M=Poly(cancel(((2*r-1)*k(r)*gamma*F0(a)-gamma*F0(r*a)
                    +32*(1-r)*k(r)*F0(a/2))/(a*r*(r-1)*(2*r-1))),r,a,domain='ZZ')
    assert M.degree_list()==(4,5)
    def A(f): return Poly(f,a,modulus=p)
    res=[]
    for i,u in enumerate(rt):
        for w in rt[i+1:]:
            C0=A(C(u,w)); D0=A(den(u))
            assert C0.degree()==4 and C0.gcd(D0).degree()==0
            rr=(A(N(u))*D0.invert(C0)).rem(C0)
            U=A(0)
            for j in range(4,-1,-1):
                col=A(sum(c*a**ell for (i_r,ell),c in M.terms() if i_r==j))
                U=(U*rr+col).rem(C0)
            res.append(int(C0.resultant(U))%p)
    assert res==[5,160,177,3,37,154,116,39,121,57] and prod(res)%p==168
    print('PASS: exact-five proper two-escape critical prefix (38, 97, 168)')


if '--two-escape-five-critical' in __import__('sys').argv[1:]:
    two_escape_five_critical()


def two_escape_five_first_living_zero():
    """One actual grade-five probe, with its early guards at the same place."""
    import sympy as S
    from itertools import product

    X,A,r,y,s,v,T,U,Z=S.symbols("X A r y s v T U Z")
    D5=D(X)
    F0=X*D5
    assert S.Poly(D5-2*(X-3)**5,X,modulus=5).is_zero
    assert all((2*w-3)%5 for w in (1,3))
    assert all((3*3**2-4*3*(w+q)+6*w*q)%5 for w,q in [(3,3),(1,3),(3,1)])

    p=1277
    assert S.isprime(p)
    F=S.Poly(F0,X,modulus=p)
    roots=[i for i in range(p) if F.eval(i)==0 and i!=0]
    assert roots==[340,561,639,717,938]
    assert all(F.diff().eval(i) for i in roots)

    # Distinct fourth: g(1)=0 in units of the physical proper nonhead t.
    Bn=20*v*v-45*v+24
    Bd=30*(v-1)**2
    Yn=v*Bn*(150*v**4-530*v**3+705*v*v-420*v+96)
    Yd=2850*v**6-16800*v**5+40775*v**4-52350*v**3+37620*v*v-14400*v+2304
    B=Bn/Bd
    L=B*(6*B**2-15*v*B+10*v**2)/v**3
    Cden=L*(1-v)+(1-B)
    Cnum=v*L*(1-v)+B*(1-B)
    assert S.cancel(Cden+(10*v*v-15*v+6)*Yd/(4500*v**3*(v-1)**5))==0
    assert S.cancel(Cnum*Yd-Cden*Yn)==0
    g=X**2*(-24*X**3*Bd+(30*Bn+45*v*Bd)*X**2
                 -(60*v*Bn+20*v*v*Bd)*X+30*v*v*Bn)
    q=X*(X-v)*(Bd*X-Bn)*(X-1)*(Yd*X-Yn)
    assert S.expand(g.subs(X,1))==0
    JG=lambda P: S.integrate(P,X)
    jg=JG(g); jq=JG(q)
    Probe=S.Poly(2*(jg.subs(X,Z)*q.subs(X,U)-g.subs(X,U)*jq.subs(X,Z)),v,U,Z,domain="ZZ")
    Jq=S.Poly(420*jq,v,X,domain="ZZ")
    assert Probe.degree(v)==14 and Jq.degree(v)==10

    # Actual affine marker, original first-clock normalization.
    G=lambda w:w*w*(-24*w**3+(30*r+45)*w*w-(60*r+20)*w+30*r)
    k=r**3*(6*r*r-15*r+10)
    FF=lambda w:F0.subs(X,w)
    raw=(r-y)*k*G(y)*FF(A)+(y-1)*G(y)*FF(A*r)+(1-r)*k*FF(A*y)
    mark=S.Poly(raw,r,y,A,domain="ZZ").exquo(S.Poly(A*r*(r-1)*y*(y-1)*(y-r),r,y,A,domain="ZZ"))
    assert mark.degree_list()==(4,3,5)
    closed=S.Poly(sum(co*(T*v)**j*Bn**i*(v*Bd)**(4-i)*Yn**h*(v*Yd)**(3-h)
                      for (i,h,j),co in mark.terms()),v,T,domain="ZZ")
    known=180*v**4*(v-1)*(10*v*v-15*v+6)*(15*v*v-30*v+16)*Bn
    closed=closed.exquo(S.Poly(known,v,T,domain="ZZ"))

    def specialize(P,values):
        c={}
        for (i,*powers),q in P.terms():
            n=int(q)%p
            for value,j in zip(values,powers):
                n=n*pow(value,j,p)%p
            c[i]=(c.get(i,0)+n)%p
        return S.Poly.from_dict({(i,):q for i,q in c.items()},[P.gen],modulus=p)

    def P(term,w=A):return S.Poly(term,w,modulus=p)

    E=18*r**3*(s-1)**2+r*r*(-12*s**3-15*s*s+65*s-37) \
      +r*(24*s**3-25*s*s-21*s+20)-12*s**3+23*s*s-10*s
    K=6*r*r-15*r+10
    assert S.cancel((r-s)**2+r*K*(1-s)**2+(G(s)/s**2)*(r-1)**2-2*E)==0
    r_for_zero_G=s*(24*s*s-45*s+20)/(30*(s-1)**2)
    quartic=192*s**4-720*s**3+1015*s*s-635*s+150
    assert S.cancel(((r-s)**2+r*K*(1-s)**2).subs(r,r_for_zero_G)
                    -s*(6*s*s-15*s+10)**2*quartic/(2250*(s-1)**4))==0
    assert S.expand(quartic-(192*(s-S.Rational(15,16))**4
                             +S.Rational(5,2)*(s-S.Rational(7,16))**2
                             +S.Rational(1235,1024)))==0
    ds=6*s*s-15*s+10
    ns=s*(4*s*s-9*s+5)
    assert S.cancel(E.subs(r,ns/ds)*ds**3
                    -s*s*(s-2)*(4*s-5)*(s*s-5*s+5)*(3*s*s-7*s+5))==0
    assert (ns/ds).subs(s,S.Rational(5,4))==0

    def repeated_marker(t,B,N,D0):
        AD=B*D0
        Jt=F.exquo(S.Poly(X-t,X,modulus=p))
        jtN=sum((int(co)*N**(5-i)*D0**i for i,co in enumerate(Jt.all_coeffs())),P(0,B.gen))
        return B**5*jtN-N**3*(6*N**2-15*N*AD+10*AD**2)*P(Jt.as_expr().subs(X,B.as_expr()),B.gen)

    early_n=[]; early_h=[]; early_r=[]
    for t in roots:
        M=specialize(closed,(t,))
        Hguard=P(2*jg.subs(X,1),v)
        assert Hguard.degree()==4 and Hguard.gcd(M).degree()==0
        early_h.append(int(Hguard.resultant(M))%p)
        Rguard=P((2*v-1)*(5*v*v-5*v+1),v)
        Mrep=repeated_marker(t,P(t*v,v),P(t*(4-9*v+5*v*v),v),P(6-15*v+10*v*v,v))
        assert Rguard.degree()==3 and Rguard.gcd(Mrep).degree()==0
        early_r.append(int(Rguard.resultant(Mrep))%p)
        for u in roots:
            if t==u:
                continue
            U0=u*pow(t,-1,p)%p
            C=P(Yn-U0*Yd,v)
            G0=P(g.subs(X,U0),v)
            assert C.degree()==7 and C.gcd(G0).degree()==0
            early_n.append(int(C.resultant(G0))%p)
    assert len(early_n)==20 and len(early_h)==len(early_r)==5
    print("PASS p1277 early gates: 20 two-nonhead, 5 distinct H, 5 repeated H; products",
          prod(early_n)%p,prod(early_h)%p,prod(early_r)%p)

    def repeated(t,u,z):
        i0=15*z*z-20*(t+u)*z+30*t*u
        i1=12*z**3-15*(t+u)*z*z+20*t*u*z
        i2=10*z**4-12*(t+u)*z**3+15*t*u*z*z
        N=P(i2-A*i1); D=P(i1-A*i0); B=P(A); AD=B*D
        c=[P(e) for e in (-12*t**3+23*t*t*A-10*t*A*A,
                           24*t**3-25*t*t*A-21*t*A*A+20*A**3,
                           -12*t**3-15*t*t*A+65*t*A*A-37*A**3,
                           18*A*(t-A)**2)]
        C=sum((c[i]*N**i*AD**(3-i) for i in range(4)),P(0)).exquo(B)
        assert C.degree()==7                    # characteristic-zero upper bound is 7
        marker=repeated_marker(t,B,N,D)
        assert C.gcd(marker).degree()==0
        return int(C.resultant(marker))%p

    rn=[]; dn=[]; dr=0
    for t,u,z in product(roots,repeat=3):
        if t==u:
            continue
        rn.append(repeated(t,u,z))
        tu=pow(t,-1,p)
        U0=u*tu%p; Z0=z*tu%p
        C=specialize(Probe,(U0,Z0))
        M=specialize(closed,(t,))
        assert C.degree()==14 and C.gcd(M).degree()==0
        dn.append(int(C.resultant(M))%p)
        J=specialize(Jq,(Z0,))
        for equation,degree in [(v-U0,1),(Bn-U0*Bd,2),(Yn-U0*Yd,7)]:
            E=P(equation,v)
            assert E.degree()==degree and E.gcd(J).gcd(M).degree()==0
            dr+=1
    assert len(rn)==len(dn)==100 and dr==300
    print("PASS p1277 first living zero: repeated fourth (100), distinct/new fifth (100), distinct/repeated fifth (300); resultant products",prod(rn)%p,prod(dn)%p)


if '--two-escape-five-first-living-zero' in __import__('sys').argv[1:]:
    two_escape_five_first_living_zero()
