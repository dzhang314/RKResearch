
# ERK12 sixth-grade terminal-pencil checks, critical and repeated third.
# Exact SymPy over QQ/ZZ; no floating point or search over tableau entries.
from sympy import Poly, symbols, QQ, ZZ
from sympy.polys.rings import ring

def critical():
    X = symbols("X")
    tc = (0, -1, 20, -120, 300, -330, 132)
    lc = (1, -42, 420, -1680, 3150, -2772, 924)
    T, L = (Poly(sum(c*X**i for i,c in enumerate(a)), X, domain=QQ)
            for a in (tc,lc))
    C = (-16*(T*L.compose(Poly(X/2,X))-T.compose(Poly(X/2,X))*L)).exquo(Poly(X,X))
    assert tuple(reversed(C.all_coeffs())) == (
        8,-240,3360,-24660,104865,-274239,452865,-471240,297990,-103950,15246)
    assert C.is_irreducible and T.gcd(L).degree()==0
    p,z,s=277,119,pow(2,-1,277)
    assert 0==int(C.eval(z))%p and int(C.diff().eval(z))%p
    def at(cs,x):
        a=0
        for c in cs[::-1]:a=(a*x+c)%p
        return a
    def F(r,x):return at((0,0,30*r,-60*r-20,30*r+45,-24),x)
    def H(r,x):return at((0,0,0,10*r,-15*r-5,6*r+9,-4),x)
    def det(rows):
        if len(rows)==1:return rows[0][0]
        return sum((-1)**j*u*det([a[:j]+a[j+1:] for a in rows[1:]])
                  for j,u in enumerate(rows[0]) if u)%p
    tz,lz=at(tc,z),at(lc,z)
    P=tuple((a*lz-b*tz)%p for a,b in zip(tc,lc))
    assert tz*lz%p and P[-1]
    rt=[x for x in range(p) if at(P,x)==0]
    assert rt==[95,105,119,152,198,209]
    xs=[a*pow(z,-1,p)%p for a in rt]
    assert 1 in xs and s in xs
    v=w=n=m=1
    for r in xs:
        if r in (1,s):continue
        def row(x):return [F(r,x),x*F(r,x)%p,H(r,x),at(tc,x*z)]
        rows=[row(x) for x in (1,r,s)]
        v=v*det([u[:3] for u in rows])%p; n+=1
        for d in xs:
            if d in (1,r,s):continue
            w=w*det(rows+[row(d)])%p; m+=1
    assert (n-1,m-1,v,w)==(4,12,202,214)
    print("critical: degree 10 irreducible, split p=277, rank products 202 and 214",flush=True)

def repeated():
    R,r,s,z=ring('r,s,z',QQ);o=R.one
    H=[0,0,0,10*r,-15*r-5,6*r+9,-4*o]
    T=[0,-o,20*z,-120*z**2,300*z**3,-330*z**4,132*z**5]
    L=[v*z**i for i,v in enumerate((1,-42,420,-1680,3150,-2772,924))]
    N=[a*sum(L)-b*sum(T) for a,b in zip(T,L)]
    R1=sum(a*r**i for i,a in enumerate(N)).exquo(r-1)
    S1=sum(a*s**i for i,a in enumerate(N)).exquo(s-1)
    def lam(f):
     return sum(i*v*(r**(i-1)*s**2*(s-1)**2+(s-r)**2*r**2*s**2+s**(i-1)*r**2*(r-1)**2)
                for i,v in enumerate(f) if i)+f[1]*(s-r)**2*(s-1)**2*(r-1)**2
    E=lam(H).exquo(2*r**2*s**2)
    M=lam(T)
    def sat(f,extra=()):
        gs=f.ring.gens
        factors=[t for g in gs for t in (g,g-1)]
        factors.extend(extra)
        for t in factors:
            while f and not f.rem(t): f=f.exquo(t)
        return f.primitive()[1]
    D,S,Z,U=ring('s,z,r',ZZ)
    def integer(f):return f.clear_denoms()[1].set_ring(D)
    e,m,n,rn=[sat(integer(f),[S-U]) for f in (E,M,S1,R1)]
    T0=integer(sum(T)).drop(S)
    L0=integer(sum(L)).drop(S)
    # Eliminate s in two independent ways, then force the common r-root of the pencil.
    t=sat(e.resultant(m),[T0,L0])
    u=sat(e.resultant(n),[T0,L0])
    v=sat(rn.drop(S),[T0,L0])
    g=sat(t.resultant(v))
    g=g.gcd(sat(u.resultant(v))).primitive()[1]

    assert g.degree()==0 and g in (1,-1)
    print("repeated: saturated characteristic-zero gcd 1",flush=True)

critical()
repeated()


# Symmetric constant-multiplier paired pencil: measured fifth read.
def symmetric_paired_fifth():
    import sympy as s

    t, u, v, w = s.symbols("t u v w")
    A = t**3 + u*t**2 + v*t + w
    B = -A.subs(t, -t)
    Q = s.expand((t+1)*A)
    T = (t+1)*(33*t**5-30*t**3+5*t)
    qprime = s.diff(Q, t)

    def read_poly(P):
        r = s.Poly(s.rem(P,Q,t), t)
        return s.Matrix([r.nth(j) for j in range(4)])

    M = s.Matrix.hstack(*[read_poly(t**j*qprime) for j in range(4)])
    target = read_poly(s.diff(T,t))
    N = []
    for j in range(4):
        C = M.copy()
        C[:,j] = target
        N.append(C.det(method="domain-ge"))

    # The two independent symmetric coefficient equations.
    v0 = (u*u-21*w*w-s.Rational(10,11))/2
    S = 1452*(v0*v0-2*u*w-s.Rational(5,33)-14*w*w)
    S = s.Poly(s.expand(S),u,w,domain=s.ZZ).as_expr()
    N = [s.rem(s.expand(Nj.subs(v,v0)),S,u) for Nj in N]

    def primitive(P):
        return s.Poly(P,u,w).clear_denoms()[1].primitive()[1].as_expr()

    # An actual selected cubic has w!=0: the full even hull has simple roots.
    N3 = primitive(s.Poly(N[3],u,w).exquo(s.Poly(w,u,w,domain=s.QQ)).as_expr())
    J = s.Poly(sum(N[j]*t**j for j in range(3)),t,u,w).clear_denoms()[1].as_expr()
    R = s.resultant(B.subs(v,v0),J,t)
    R = primitive(s.rem(R,S,u))

    common1 = s.Poly(s.resultant(S,N3,u),w).primitive()[1]
    common2 = s.Poly(s.resultant(S,R,u),w).primitive()[1]
    assert (common1.degree(),common2.degree()) == (16,68)
    assert common1.gcd(common2).is_one
    print("symmetric paired fifth gate: exact projection degrees 16, 68; gcd 1")


symmetric_paired_fifth()


# The same fifth consumer when the selected clocks include a mirror pair.
def symmetric_paired_fifth_full_reflection():
    import sympy as p

    v, s, t = p.symbols("v s t")
    T=(t+1)*(33*t**5-30*t**3+5*t)
    ep=165*v*v-90*v+5
    gp=ep+33*v*v-30*v+5
    m, n=2*(1-s)*v, 2*(v-s)
    delta=4*v*(1-v)*(v-s*s)
    U, B=m*ep-n*v*gp, m*gp-n*ep
    d0=(1-v)**2*(1+s)
    C=8*delta-(1-v)*(1+s)*(U-B)

    def exact(P, divisor):
        return p.Poly(P,v,s,domain=p.QQ).exquo(p.Poly(divisor,v,s)).as_expr()

    def primitive(P):
        return p.Poly(P,v,s).clear_denoms()[1].primitive()[1].as_expr()

    j0,j1,j2,den=[exact(h,2*(v-1)) for h in
                 (d0*U-v*C,d0*B,C,d0*delta)]
    at_single=(j0+j1*s+j2*s*s)*(s+1)*(s*s-v)-den*p.diff(T,t).subs(t,s)
    membership=primitive(exact(at_single,(s+1)*(s*s-v)))
    at_mate=primitive(exact(j0-j1*s+j2*s*s,s*s-v))

    D,N=1-21*v*s*s,p.Rational(10,11)-v-s*s
    E,M=v+s*s-14*v*s*s,p.Rational(5,33)-v*s*s
    sym=primitive(N*E-M*D)
    other=primitive((D*j0+N*j2)**2-D*N*j1*j1)

    def project(P):
        return p.Poly(p.resultant(sym,P,v),s).primitive()[1]

    R,Rm,Rp=map(project,(membership,at_mate,other))
    H=21*s**4-14*s*s+1
    Z=33*s**4-30*s*s+5
    assert (R.degree(),Rm.degree(),Rp.degree())==(26,16,56)
    assert R.gcd(Rm).monic()==p.Poly(H*Z,s).monic()
    assert R.gcd(Rp).monic()==p.Poly(s*s*Z,s).monic()
    # At the only unguarded projected factor, the original linear equation
    # D*w=N is inconsistent. Verify the reduced symmetric equation here.
    C0=-33*(N*E-M*D)
    assert p.rem(C0-(8*(5*s*s-1)*v-8*(s*s-p.Rational(3,7))),H,s)==0
    assert p.Rational(21,25)-p.Rational(14,5)+1!=0
    print("symmetric full reflected pair: degrees 26/16/56, both fifth choices excluded")


symmetric_paired_fifth_full_reflection()


# Symmetric distinct fourth, using only the original sixth-read gates.
def symmetric_paired_distinct_fourth():
    import sympy as s
    from sympy.polys.rings import ring

    r,a,b,t,x=s.symbols("r a b t x")
    Q=6*r*r-15*r+10
    k=r**3*Q
    dc=(-1,20,-120,300,-330,132)
    lc=(1,-42,420,-1680,3150,-2772,924)
    D=lambda x:sum(c*x**i for i,c in enumerate(dc))
    L=lambda x:sum(c*x**i for i,c in enumerate(lc))
    V=lambda x:sum((i+1)*c*x**i for i,c in enumerate(dc))
    def num(e,*gens):
        return s.Poly(s.cancel(e).as_numer_denom()[0],*gens).primitive()[1]

    # Noncritical: the first two labels reflect.
    z=1/(1+r)
    nu=s.cancel(V(r*z)-k*V(z))
    v=s.cancel(nu/(r-1))
    D0=s.cancel((Q+1)*v+Q*(r-1)**2)
    S0=s.cancel((Q+r)*v+(1+r)*Q*(r-1)**2)
    P0=r*Q*(r-1)**2
    # If the next two reflect too, the secant forces r*Q+1=0.
    dprod=s.cancel(-r*(r-1)**2/(nu-(r-1)**2))
    square=s.cancel(1-4*z*z*dprod)
    ell=s.cancel(-L(z)/((2*z-1)*D(z)))
    q=num(r*Q+1,r)
    p=num((231+66*ell)*square**3+(-315-60*ell)*square**2+(105+10*ell)*square-5,r)
    assert (q.degree(),p.degree())==(3,32) and q.gcd(p).is_one
    # If the next two select unlike pairs, compare the whole centered hull.
    sigma=s.cancel(2*z*S0/D0-2)
    pi=s.cancel(4*z*z*P0/D0-2*z*S0/D0+1)
    v0=(2*z-1)**2
    q4=s.cancel(2*pi-sigma**2)
    c4=s.cancel(pi**2)
    n1=num(q4-v0+s.Rational(10,11)+21*v0*c4,r)
    n2=num(c4-v0*q4-s.Rational(5,33)-14*v0*c4,r)
    assert (n1.degree(),n2.degree())==(26,26) and n1.gcd(n2).is_one

    # Noncritical: the first two do not reflect, but the other two are their mates.
    R,rr=ring('r',s.ZZ)
    QQ=6*rr*rr-15*rr+10
    kk=rr**3*QQ
    W=2*rr*(QQ+1)
    U=rr*QQ+1
    U2=rr*U
    def homog(cs,U):
        return sum(c*U**i*W**(len(cs)-i-1) for i,c in enumerate(cs))
    nv=homog([(i+1)*c for i,c in enumerate(dc)],U2)-kk*homog([(i+1)*c for i,c in enumerate(dc)],U)
    pp=(W-U)*(W-U2)
    ss=2*W-U-U2
    e1=rr*rr*pp*nv+kk*(rr-1)**2*W**5*(pp-U*ss+U*U)
    e2=homog(lc,U)*(2*U2-W)*homog(dc,U2)-homog(lc,U2)*(2*U-W)*homog(dc,U)
    assert (e1.degree(),e2.degree())==(29,42)
    assert e1.gcd(e2).primitive()[1]==rr**6*(rr-1)

    def determinant(a,r,d):
        F=lambda x:-24*x**5+(30*r+45)*x**4-(60*r+20)*x**3+30*r*x*x
        H=lambda x:-4*x**6+(6*r+9)*x**5-(15*r+5)*x**4+10*r*x**3
        def row(x):
            return [F(x),x*F(x),H(x),x*D(a*x)]
        M=s.Matrix([[s.cancel(z) for z in row(x)] for x in (s.Rational(1),r,s.Rational(1,2))])
        return sum((-1)**(3+j)*M[:,[i for i in range(4) if i!=j]].det(method="domain-ge")*d0
                   for j,d0 in enumerate(row(d)))

    # Critical: a and a/2 in different pairs, the other reads their two mates.
    P=num(L(a)*(a-1)*D(a/2)-L(a/2)*(2*a-1)*D(a),a)
    for bb,dd in [(1-a,1-a/2),(1-a/2,1-a)]:
        d=num(determinant(a,bb/a,dd/a),a)
        assert (P.degree(),d.degree())==(10,17)
        assert P.gcd(d).monic()==s.Poly(a-s.Rational(2,3),a,domain=s.QQ)
    # Critical: a and a/2 themselves a pair, so a=2/3.
    z=s.Rational(2,3)
    ell=-L(z)/((2*z-1)*D(z))
    Nb=num(L(b)+ell*(2*b-1)*D(b),b).exquo(s.Poly((3*b-1)*(3*b-2),b)).primitive()[1]
    # Critical: a,b reflect; a/2 and fourth belong to two different pairs.
    P8=P.exquo(s.Poly(a*(3*a-2),a)).primitive()[1]
    p0,p1=(2*a-1)**2,(a-1)**2
    d0,n0=1-21*p0*p1,s.Rational(10,11)-p0-p1
    q=num(d0*t*t-n0,t,a)
    assert P8.degree()==8
    print("symmetric noncritical fourth: first two reflected or two full pairs excluded")

    # Finish all critical arrangements: one or two fourth/second reads on
    # the last reflected pair, or arbitrary distinct b,d when a,a/2 reflect.
    mates=((1-a,(1+t)/2),(1-a/2,(1+t)/2),((1+t)/2,1-a),
           ((1+t)/2,1-a/2),((1+t)/2,(1-t)/2))
    shapes=((6,16,56),(6,16,56),(9,15,66),(9,15,66),(14,11,76))
    for (bb,dd), shape in zip(mates,shapes):
        H=num(determinant(a,bb/a,dd/a),t,a)
        rr=s.Poly(s.resultant(H.as_expr(),q.as_expr(),t),a).primitive()[1]
        assert (H.degree(t),H.degree(a),rr.degree())==shape
        assert rr.gcd(P8).is_one

    dd=s.symbols("dd")
    fixed=s.Rational(2,3)
    Nbd=s.Poly(Nb.as_expr().subs(b,dd),dd)
    H=num(determinant(fixed,b/fixed,dd/fixed),dd,b)
    H=H.exquo(s.Poly(dd-b,dd,b)).primitive()[1]
    R=s.Poly(s.resultant(H.as_expr(),Nbd.as_expr(),dd),b).primitive()[1]
    assert (H.degree(dd),H.degree(b),R.degree())==(5,8,32)
    assert R.gcd(Nb).is_one
    print("symmetric critical distinct fourth: every reflection placement excluded")


symmetric_paired_distinct_fourth()


# Last symmetric noncritical arrangements: three small square-label systems.
def symmetric_noncritical_one_pair():
    import sympy as s

    a,r=s.symbols("a r")
    Q=6*r*r-15*r+10
    k=r**3*Q

    # Derivative of physical T=X D5(X); normalized T'(r)=V(ar).
    def V(x):
        return -1+40*x-360*x*x+1200*x**3-1650*x**4+792*x**5

    nu=V(a*r)-k*V(a)
    p=(2*a-1)**2
    q=(2*a*r-1)**2

    def primitive(z,*variables):
        return s.Poly(s.expand(z),*variables).clear_denoms()[1].primitive()[1]

    def equations(case):
        if case=="last pair":
            W=r*Q+1
            P=a*r*((Q+1)-a*(Q+r))
            E=r*r*P*nu+k*(r-1)**2*(P-a*W+a*a*W)
            Z,D=W-4*P,W
        else:
            O=1-(a if case=="mate of first" else a*r)
            W=r*Q*(O-a)+O-r*a
            P=a*(r*Q*(O-a)+r*(O-r*a))
            E=r*r*O*P*nu+k*(r-1)**2*(O-a)*(P-a*W)
            Z,D=(2*P-W)**2,W**2
        F=(p+q-s.Rational(10,11))*D+(1-21*p*q)*Z
        G=(p*q-s.Rational(5,33))*D+(p+q-14*p*q)*Z
        return [primitive(u,a,r) for u in (E,F,G)],W

    def guarded_system(case):
        system,W=equations(case)
        for expression in (a,r,r-1,a-1,a*r-1,2*a-1,2*a*r-1,a*(1+r)-1,W):
            guard=primitive(expression,a,r)
            for i,p0 in enumerate(system):
                while True:
                    g=p0.gcd(guard)
                    if g.total_degree()==0:
                        break
                    p0=p0.exquo(g).primitive()[1]
                system[i]=p0
        return system

    S=6*r**3-9*r*r-3*r+10
    records=(
        ("last pair",(66,66,56),r**10*(3*r*r-7*r+5)**2*(r*Q+1)),
        ("mate of first",(102,102,120),r**14*(r-1)**4*Q**2*(12*r*r-29*r+21)**2),
        ("mate of second",(120,120,132),r**20*(r-1)**4*Q**2*S**2),
    )
    for case,degrees,expected in records:
        pol=guarded_system(case)
        proj=[primitive(s.resultant(pol[i].as_expr(),pol[j].as_expr(),a),r)
              for i,j in ((0,1),(0,2),(1,2))]
        assert tuple(P.degree() for P in proj)==degrees
        assert proj[0].gcd(proj[1]).gcd(proj[2]).monic()==s.Poly(expected,r).monic()

    # The sole exceptional factor is irreducible (degree three, no root mod 29).
    Fp=s.Poly(S,r,modulus=29)
    assert Fp.degree()==3 and all(Fp.eval(i)%29 for i in range(29))
    theta=s.CRootOf(S,0)
    K=s.QQ.algebraic_field(theta)
    def mod_cubic(p0):
        coeffs={}
        for (i,j),value in p0.terms():
            coeffs[i]=coeffs.get(i,0)+value*r**j
        return s.Poly.from_dict({
            (i,):K.dtype([s.QQ.convert(k) for k in s.Poly(s.rem(c,S,r),r).all_coeffs()],
                         K.mod.to_list(),s.QQ)
            for i,c in coeffs.items()},a,domain=K)

    # Use the original unsaturated equations at the exceptional specialization.
    p0,p1,p2=map(mod_cubic,equations("mate of second")[0])
    assert (p0.degree(),p1.degree(),p2.degree())==(7,6,6)
    assert p0.gcd(p1).gcd(p2).is_one
    print("symmetric noncritical one-pair: projection guards and cubic a-gcd one")


symmetric_noncritical_one_pair()
