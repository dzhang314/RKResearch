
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


# An actual half-clock anywhere in the living-origin paired pencil.
def paired_half_first():
    import sympy as s

    a, b, x = s.symbols("a b x")
    c = a / 2
    D = 132*x**5 - 330*x**4 + 300*x**3 - 120*x**2 + 20*x - 1
    L = 924*x**6 - 2772*x**5 + 3150*x**4 - 1680*x**3 + 420*x**2 - 42*x + 1
    T = x*D
    F = -24*x**5 + (30*b+45*a)*x**4 - (60*a*b+20*a*a)*x**3 + 30*a*a*b*x*x
    H = s.integrate(F, x)
    assert s.expand(s.diff(F,x)+120*x*(x-a)*(x-b)*(x-c)) == 0

    def at(f, y):
        return f.subs(x, y)

    def prim(f, *gens):
        out = s.Poly(f, *gens, domain=s.QQ).clear_denoms(convert=True)[1].primitive()[1]
        return -out if out.LC() < 0 else out

    def divide(f, q, *gens):
        return s.Poly(f, *gens, domain=s.QQ).exquo(s.Poly(q, *gens, domain=s.QQ)).as_expr()

    pencil = (a-c)*at(D,a)*at(D,c)*L - (
         at(L,c)*at(D,a)*(a-x) + at(L,a)*at(D,c)*(x-c)
    )*D
    K4 = prim(divide(pencil, a*(x-a)*(x-c), a, x), a, x).as_expr()
    K4b = at(K4, b)
    U, rem = s.div(s.Poly(K4,x), s.Poly(x-b,x))
    assert s.expand(rem.as_expr()-K4b) == 0
    k, l, m, n = U.all_coeffs()

    models = [F, x*F, T, H]
    M = s.Matrix([[s.expand(at(model,y)) for model in models] for y in (a,b,c)])
    aux = a**5*b*(a-2*b)*(a-b)
    cof = [divide((-1)**j*M[:,[i for i in range(4) if i!=j]].det(),aux,a,b)
           for j in range(4)]
    R = divide(sum(q*f for q,f in zip(cof,models)), x*(x-a)*(x-b)*(x-c), a,b,x)
    A, B, C = s.Poly(R,x).all_coeffs()
    def quotient_test(A,B,C):
        return (k*(B*B-A*C)-l*A*B+m*A*A, k*B*C-l*A*C+n*A*A)
    def project(equations):
        return tuple(prim(s.resultant(K4b,prim(q,a,b).as_expr(),b),a)
                     for q in equations)
    fresh = quotient_test(A,B,C)
    repeat = (s.resultant(U.as_expr(),R,x), s.resultant(U.as_expr(),cof[0]+cof[1]*x,x))

    G = prim(s.Poly(K4,x).LC(),a)
    assert G.degree() == 8
    for name, equations, expected, power in [
        ("fresh", fresh,(184,192),3),
        ("repeat",repeat,(316,260),4),
    ]:
        projected = project(equations)
        assert tuple(q.degree() for q in projected) == expected
        g = prim(s.gcd(*projected).as_expr(),a)
        assert g == G**power
        print(name, expected, "gcd lead power", power)


    # If half is fourth, recover the nonzero minor at a,b,a/2.
    r, X = s.symbols("r X")
    S = 18*r**3-39*r*r+25*r-3
    assert prim(divide(cof[2].subs(b,a*r),a**9,a,r),r) == prim(r*r*S,r)
    N3 = divide(cof[3].subs(b,a*r),a**4,a,r)
    rank_projection = prim(s.resultant(K4b.subs(b,a*r),N3,a),r)
    assert rank_projection.degree() == 68 and rank_projection.gcd(prim(S,r)).degree() == 0

    # If half is second: actual noncritical distinct fourth.
    Ta = X*D.subs(x,a*X)
    nu = s.diff(Ta,X).subs(X,s.Rational(1,2))-s.diff(Ta,X).subs(X,1)/2
    q = (1-10*nu)*x*x - a*(s.Rational(3,2)-9*nu)*x + a*a/2
    rest = s.Poly(s.prem(K4,q,x),x)
    coeffs = [prim(rest.nth(i),a) for i in range(2)]
    assert [p.degree() for p in coeffs] == [23,26] and coeffs[0].gcd(coeffs[1]).degree() == 0

    # If half is second: actual repeated third.
    zs = s.symbols("z_s")
    nodes = (0,1,s.Rational(1,2),zs)
    Q4 = s.prod(X-i for i in nodes)
    def hermite(derivative):
        return s.factor(sum(derivative.subs(X,i)/s.diff(Q4,X).subs(X,i)**2 for i in nodes))
    Fn = F.subs({a:1,b:s.Rational(1,2),x:X})
    factor = -8*(2*zs-3)*(6*zs*zs-9*zs+4)/((zs-1)**2*(2*zs-1)**2)
    assert s.cancel(hermite(Fn)-factor) == 0
    third = s.Rational(3,2)
    lhs = prim(hermite(s.diff(Ta,X)).subs(zs,third),a)
    rhs = prim(K4.subs(x,3*a/2),a)
    assert lhs.gcd(rhs).degree() == 0
    print("half-fourth minor (68); half-second distinct (23,26) and repeat excluded")


    # Half is unvisited, first four distinct: the actual secant quadratic in physical clocks.
    qn = 6*b*b-15*a*b+10*a*a
    N = a**5*at(s.diff(T,x),b)-b**3*qn*at(s.diff(T,x),a)
    Z = (b-a)**3
    quad = ((qn+a*a)*N+a*a*qn*Z,
            -a*((qn+a*b)*N+a*(a+b)*qn*Z), a**3*b*qn*Z)
    out = project(quotient_test(*quad))
    assert tuple(p.degree() for p in out) == (240,240)
    assert prim(s.gcd(*out).as_expr(),a) == G**3*prim(K4.subs(x,a),a)**2
    print("half unvisited, distinct fourth: (240,240), simple-hull guards",flush=True)

    # Half is unvisited, repeated third: two genuine Hermite derivatives.
    z = s.symbols("z")
    Q = x*(x-a)*(x-b)*(x-z)
    den = a*a*b*b*z*z*(a-b)**2*(a-z)**2*(b-z)**2
    def cleared_hermite(f):
        return s.expand(sum(s.cancel(at(f,i)*den/at(s.diff(Q,x),i)**2)
                            for i in (0,a,b,z)))
    H1 = divide(cleared_hermite(F),a*a*b*b*z*z,a,b,z)
    T1 = cleared_hermite(s.diff(T,x))
    out = project([s.resultant(U.as_expr().subs(x,z),prim(f,a,b,z).as_expr(),z)
                   for f in (H1,T1)])
    assert tuple(p.degree() for p in out) == (264,428)
    assert prim(s.gcd(*out).as_expr(),a) == G**9
    print("half unvisited, repeated third: (264,428), gcd lead power 9")


paired_half_first()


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

    r,a=s.symbols("r a")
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

    print("symmetric noncritical fourth: first two reflected or two full pairs excluded")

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

# Actual fifth repeats the third or fourth, with the first four distinct.
def paired_repeat_fifth():
    import sympy as s
    a,r,e,x=s.symbols("a r e x")
    def prim(f,*g):return s.Poly(f,*g,domain='QQ').clear_denoms(convert=True)[1].primitive()[1]
    def strip(f,guards,*g):
     p=prim(f,*g)
     for q in guards:
      q=s.Poly(q,*g,domain='ZZ')
      while p and p.div(q)[1].is_zero:p=p.exquo(q)
     return p.primitive()[1]
    Q=6*r*r-15*r+10
    k=r**3*Q
    W=r*Q*(e-1)+(e-r)
    V=r*Q*(e-1)+r*(e-r)
    q4=x*(x-1)*(x-r)*(x-e)
    D=lambda z:-1+20*z-120*z**2+300*z**3-330*z**4+132*z**5
    L=lambda z:1-42*z+420*z**2-1680*z**3+3150*z**4-2772*z**5+924*z**6
    T=x*D(a*x)
    F=-24*x**5+(30*r+45)*x**4-(60*r+20)*x**3+30*r*x*x
    den=r*r*e*e*(r-1)**2*(e-1)**2*(e-r)**2
    def lam(P):
     return s.expand(sum(s.cancel(den*P.subs(x,i)/s.diff(q4,x).subs(x,i)**2) for i in [0,1,r,e]))
    G=strip(lam(F),[r,r-1,e,e-1,e-r],r,e)
    M=strip(lam(s.diff(T,x)),[r,r-1,e,e-1,e-r],a,r,e)
    nu=s.diff(T,x).subs(x,r)-k*s.diff(T,x).subs(x,1)
    U=strip(r*r*e*V*nu+k*(r-1)**2*(e-1)*(V-W),[a,r,r-1,e,e-1,e-r,W],a,r,e)
    Pin=(1-r)*D(a)*D(a*r)*L(a*x)-(L(a*r)*D(a)*(1-x)+L(a)*D(a*r)*(x-r))*D(a*x)
    N=strip(Pin.subs(x,e),[a,r,r-1,e,e-1,e-r],a,r,e)
    assert tuple((p.degree(a),p.degree(r),p.degree(e)) for p in (M,U,N)) == ((5,5,5),(5,6,2),(12,4,4))
    R,aa,rr,ee=ring('a,r,e',s.ZZ)
    K,Rr,Re=ring('e,r',s.ZZ)
    def RR(p): return R.from_expr(p.as_expr())
    def EK(p): return K.from_expr(p.as_expr())
    m,u=map(RR,(M,U))
    v=EK(G)

    def sat(f,gs):
     for g in gs:
      while f and not f.rem(g):f=f.exquo(g)
     return f.primitive()[1]

    arp=m.resultant(u)
    assert (arp.degree(0),arp.degree(1)) == (55,35)
    ar=arp.set_ring(K)
    ar=sat(ar,[Rr,Rr-1,Re,Re-1,Re-Rr,K.from_expr(W),K.from_expr(Q)])
    w=v.resultant(ar)
    assert w.degree() == 205
    A108=strip(w.as_expr(),[r,r-1,2*r-1,Q],r)
    assert A108.degree()==108 and G.degree(e)==3

    # A rational factor must have a degree that occurs at all three primes.
    possible=set(range(109))
    for p, degrees in ((19,(6,6,8,12,76)), (29,(1,2,11,94)), (31,(2,3,3,36,64))):
     P=s.Poly(A108.as_expr(),r,modulus=p)
     assert P.degree()==108
     factors=P.factor_list()[1]
     assert tuple(sorted(f.degree() for f,n in factors for _ in range(n)))==degrees
     sums={0}
     for degree in degrees: sums |= {d+degree for d in sums}
     possible &= sums
    assert possible=={0,108}

    p=109
    P=s.Poly(A108.as_expr(),r,modulus=p)
    assert P.degree()==108 and int(P.eval(8))%p==0 and int(P.diff().eval(8))%p
    Ge=s.Poly(G.as_expr().subs(r,8),e,modulus=p)
    assert Ge.degree()==3
    assert [j for j in range(p) if int(Ge.eval(j))%p==0]==[18,52,90]
    for e0, lc, degree in zip((18,52,90),((37,9),(31,99),(39,26)),(0,1,0)):
     m0,u0,n0=(s.Poly(f.as_expr().subs({r:8,e:e0}),a,modulus=p) for f in (M,U,N))
     assert m0.degree()==u0.degree()==5 and tuple(int(f.LC())%p for f in (m0,u0))==lc
     gg=m0.gcd(u0).monic()
     assert gg.degree()==degree
     if degree:
      assert gg==s.Poly(a+23,a,modulus=p) and int(n0.eval(-23))%p==23
     assert gg.gcd(n0).degree()==0
    print("repeated-third/fourth fifth: irreducible degree 108; p109 r=8 e=18,52,90; pencil residual 23")


paired_repeat_fifth()

# Actual fifth repeats one of the first two after four distinct labels.
def paired_repeat_first_two():
    import sympy as s

    X,a,r,u=s.symbols("X a r u")
    Q=6*r*r-15*r+10
    W=Q+1
    S=((r*Q+1)*u+Q+r)/W
    q=X*X-S*X+r*u
    F=-24*X**5+(30*r+45)*X**4-(60*r+20)*X**3+30*r*X*X
    H=s.integrate(F,X)
    def D5(x):
        return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
    def L6(x):
        return 924*x**6-2772*x**5+3150*x**4-1680*x**3+420*x*x-42*x+1
    T=X*D5(a*X)
    Q5=X*(X-1)*(X-r)*q
    mu=W/((r-1)**2*(u-1))

    def prim(f,*gens):
        p=s.Poly(s.cancel(f).as_numer_denom()[0],*gens,domain=s.QQ)
        return p.clear_denoms(convert=True)[1].primitive()[1]
    def strip(f,guards,*gens):
        f=prim(f,*gens)
        for guard in guards:
            g=prim(guard,*gens)
            while f and f.rem(g).is_zero:
                f=f.exquo(g)
        return f.primitive()[1]
    def remainder(f):
        # Horner reduction modulo the true monic X^2-SX+ru.
        p=s.Poly(f,X)
        c,l=s.S.Zero,s.S.Zero
        for i in range(p.degree(),-1,-1):
            c,l=s.cancel(p.nth(i)-r*u*l),s.cancel(c+S*l)
        return c,l

    R,aa,rr,uu=ring("a,r,u",s.ZZ)
    K,Uu,Rr=ring("u,r",s.ZZ)
    guards=[r,r-1,u,u-1,Q,W,2*r-1]
    def sat(f,gs):
        for g in gs:
            while f and not f.rem(g):
                f=f.exquo(g)
        return f.primitive()[1]

    Tp=s.diff(T,X)
    nu=Tp.subs(X,r)-r**3*Q*Tp.subs(X,1)
    P=strip(u*W*nu+Q*(r-1)**3*(u-1),guards[:-1]+[a],a,r,u)
    assert tuple(P.degree(x) for x in (a,r,u))==(5,6,1)
    hp=remainder(s.diff(H+mu*X*Q5,X))
    rho=2*r*r-6*r+5
    assert s.discriminant(rho,r)==-4

    prime=29
    def residue(poly,var,values):
        return s.Poly(poly.as_expr().subs(values),var,modulus=prime)

    cases=(
        (s.S.One,r,6,((65,15),(80,15)),(99,129),69,10,3,
         ((6,(8,8,12),None,()),(26,(25,3,26),-1,(2,24)))),
        (r,s.S.One,5,((70,15),(85,15)),(114,144),74,16,27,
         ((5,(9,20,10),5,(20,8)),(8,(26,12,23),None,()))),
    )
    for e,f,gr,adegrees,rdegrees,dphi,r0,glead,records in cases:
        fx=remainder((X-e)*s.diff(F,X))
        G=strip(hp[0]*fx[1]-hp[1]*fx[0],guards,r,u)
        assert (G.degree(r),G.degree(u))==(gr,2)
        he,hf=H.subs(X,e),H.subs(X,f)
        te,tf=T.subs(X,e),T.subs(X,f)
        C=X*(X-1)*(X-r)
        Sf=(f-e)*F.subs(X,f)*(T*he-H*te)-(tf*he-hf*te)*(X-e)*F
        MM=[strip(h,guards+[a],a,r,u) for h in remainder(s.cancel(Sf/C))]
        assert all(h.degree(a)==5 and h.degree(u)==2 for h in MM)
        proj=[]
        for M,degrees in zip(MM,adegrees):
            A=R.from_expr(P.as_expr()).resultant(R.from_expr(M.as_expr()))
            assert (A.degree(0),A.degree(1))==degrees
            A=sat(A.set_ring(K),[K.from_expr(g) for g in guards])
            U=K.from_expr(G.as_expr()).resultant(A)
            proj.append(strip(U.as_expr(),[r,r-1,2*r-1,Q,W],r))
        assert tuple(f0.degree() for f0 in proj)==rdegrees
        phi=proj[0].gcd(proj[1]).primitive()[1]
        if e==r:
            assert phi.degree()==84
            phi=phi.exquo(s.Poly(rho**5,r))
        assert phi.degree()==dphi and phi.is_irreducible
        fp=residue(phi,r,{})
        assert fp.degree()==dphi and fp.eval(r0)%prime==0 and fp.diff().eval(r0)%prime
        gp=residue(G,u,{r:r0})
        assert gp.degree()==2 and gp.LC()%prime==glead
        assert [j for j in range(prime) if gp.eval(j)%prime==0]==[row[0] for row in records]
        for u0,lcs,a0,expected in records:
            pols=[residue(f0,a,{r:r0,u:u0}) for f0 in [P]+MM]
            assert all(poly.degree()==5 for poly in pols)
            assert tuple(int(poly.LC())%prime for poly in pols)==lcs
            gcd=pols[0].gcd(pols[1]).gcd(pols[2]).monic()
            assert gcd==s.Poly(1 if a0 is None else a-a0,a,modulus=prime)
            if a0 is not None:
                w0=int(W.subs(r,r0))%prime
                assert w0
                q0=s.Poly(X*X-int(s.cancel(S.subs({r:r0,u:u0})*W.subs(r,r0)))*pow(w0,-1,prime)*X+r0*u0,
                          X,modulus=prime)
                da,db=D5(a0)%prime,D5(a0*r0)%prime
                la,lb=L6(a0)%prime,L6(a0*r0)%prime
                N=(1-r0)*da*db*L6(a0*X)-(lb*da*(1-X)+la*db*(X-r0))*D5(a0*X)
                rem=s.Poly(N,X,modulus=prime).rem(q0)
                assert tuple(int(rem.nth(i))%prime for i in (0,1))==expected
                assert any(expected)
        print(f"repeat {e}: projection {rdegrees}, irreducible {dphi}, p29 r={r0}, all places excluded",
              flush=True)


paired_repeat_first_two()

# The any-three true sixth reads needed for the eighth-label chronology.
def paired_sixth_label_by_eight():
    import sympy as s
    x,z,u=s.symbols("x r u")
    Q0=6*z*z-15*z+10
    W0=Q0+1
    q0=x*x-((z*Q0+1)*u+Q0+z)*x/W0+z*u
    dq0=s.diff(q0,x)
    A1=Q0+6-3*z
    B1=z*Q0-2*z+5
    Ar=(6*z-3)*Q0+z
    Br=(5*z-2)*Q0+1
    l1=2/(z-1)-2-dq0.subs(x,1)/q0.subs(x,1)
    lr=2/z+2/(z-1)+dq0.subs(x,z)/q0.subs(x,z)
    assert s.cancel(l1*(z-1)*(u-1)-(B1*u-A1))==0
    assert s.cancel(lr*z*Q0*(z-1)*(u-1)-(Br*u-Ar))==0
    assert all(s.gcd(s.Poly(A,z),s.Poly(B,z)).degree()==0 for A,B in [(A1,B1),(Ar,Br)])

    R,X,a,r=ring("X,a,r",s.ZZ)
    D=lambda t:132*t**5-330*t**4+300*t**3-120*t*t+20*t-1
    L=lambda t:924*t**6-2772*t**5+3150*t**4-1680*t**3+420*t*t-42*t+1
    V=lambda t:792*t**5-1650*t**4+1200*t**3-360*t*t+40*t-1
    Q=R.from_expr(Q0)
    W=Q+1
    nu=V(a*r)-r**3*Q*V(a)
    N=(1-r)*D(a)*D(a*r)*L(a*X)-(L(a*r)*D(a)*(1-X)+L(a)*D(a*r)*(X-r))*D(a*X)
    for factor in (X-1,X-r,a,r-1):
        N=N.exquo(factor)
    def strip(f,guards):
        for factor in guards:
            while f and not f.rem(factor):
                f=f.exquo(factor)
        return f.primitive()[1]

    for A,B,ad,rd,sd in (
        (R.from_expr(A1),R.from_expr(B1),((5,6),(12,13),(11,13)),(137,131),(112,119)),
        (R.from_expr(Ar),R.from_expr(Br),((5,7),(12,16),(11,16)),(164,157),(135,145)),
    ):
        sf=(r*Q+1)*A+(Q+r)*B
        q=W*B*X*X-sf*X+r*W*A
        guards=[a,r,r-1,2*r-1,W,Q,B,A,r*A]
        T=strip(A*W*nu+Q*(r-1)**3*(A-B),guards).drop(X)
        remainder=N.prem(q)
        M=[strip(R.from_dict({(0,i,j):c for (k,i,j),c in remainder.items() if k==t}),guards).drop(X)
           for t in (0,1)]
        assert [tuple(m.degree(j) for j in (0,1)) for m in [T]+M]==list(ad)
        proj=[]
        for m,d,ds in zip(M,rd,sd):
            f=T.resultant(m)
            assert f.degree()==d
            g=strip(f,[f.ring.from_expr(t.as_expr()) for t in guards if t.degree(a)==0])
            assert g.degree()==ds
            proj.append(s.Poly(g.as_expr(),z))
        assert proj[0].gcd(proj[1]).degree()==0
        print("any-three true F6 guard:",sd,"gcd one",flush=True)


paired_sixth_label_by_eight()
