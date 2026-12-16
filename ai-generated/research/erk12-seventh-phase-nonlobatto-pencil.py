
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
