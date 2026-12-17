"""Exact middle no-straddler cuts with ordinary endpoints."""
from itertools import combinations
from sys import argv

from sympy import AlgebraicNumber, Dummy, Poly, QQ, S, expand, symbols
from sympy.polys.domains import GF
from sympy.polys.rings import ring


def gauss_field():
    a0 = symbols("a")
    quartic = Poly(126*a0**4-252*a0**3+154*a0**2-28*a0+1,a0,domain=QQ)
    assert quartic.is_irreducible
    assert (quartic*Poly(2*a0-1,a0)).as_expr() == (
        252*a0**5-630*a0**4+560*a0**3-210*a0*a0+30*a0-1
    )
    return QQ.algebraic_field(AlgebraicNumber((quartic,Dummy("a"))))


def middle_moment_gcds():
    K = gauss_field()
    for centered in (False,True):
        field = QQ if centered else K
        T,t = ring("gamma",field)
        RX,x = ring("X",T)
        a = T(QQ(1,2) if centered else K.unit)

        def J(f):
            return sum((RX({(i+1,):c/(i+1)}) for (i,),c in f.items()),RX.zero)

        def I(f):
            return sum((c/(i+1) for (i,),c in f.items()),T.zero)

        left = (4*t-a,2*a-t,(a+t)/2)
        right = (2-4*t-a,2*a+t-1,(1+a-t)/2)
        caps = []
        for i,r in enumerate(left):
            for j,s in enumerate(right):
                if centered and i == j:
                    continue
                QL,QR = (x-t)*(x-r),(x-1+t)*(x-s)
                L,R = (x-a)*QL,(x-a)*QR
                m,n,o,p,q = (I(x**k*(x-a)*QL*QR) for k in range(5))
                v0,v1,v2 = n*p-o*o,n*o-m*p,m*o-n*n
                top = v0*o+v1*p+v2*q
                c0,cv,cw,cp = (I(f*J(g)) for f,g in
                               ((x*R,x*L),(x*R,L),(R,x*L),(R,L)))
                slope = cw-cv
                constant = v2*c0+v1*cw+v0*cp
                cut = constant**2-v1*slope*constant+v0*v2*slope**2
                assert top and cut and top.gcd(cut).degree() == 0
                caps.append((top.degree(),cut.degree()))
        assert len(caps) == (6 if centered else 9)
        print("Centered mixed" if centered else "Noncentral",len(caps),
              "exact moment/primitive gcds one, degree pairs",caps)


def quotient_tools(F,p,lo=0,hi=1):
    u = F.gen

    def red(f):
        f = f if isinstance(f,Poly) else Poly(f,u,domain=QQ)
        return Poly.from_dict({t:int(c.p)*pow(int(c.q),-1,p)%p for t,c in f.terms()},
                              u,modulus=p)

    O = red(F)
    assert O.degree() == F.degree() and O.LC() == 1

    class V:
        def __init__(self,v):
            self.f = (v.f if isinstance(v,V) else
                      v if isinstance(v,Poly) and v.domain == O.domain else red(v)).rem(O)

        def __add__(self,v):
            return V(self.f+V(v).f)
        __radd__ = __add__

        def __neg__(self):
            return V(-self.f)

        def __sub__(self,v):
            return self+-V(v)

        def __rsub__(self,v):
            return V(v)+-self

        def __mul__(self,v):
            return V(self.f*V(v).f)
        __rmul__ = __mul__

        def __pow__(self,i):
            assert isinstance(i,int) and i >= 0
            return V(self.f**i)

        def unit(self):
            assert self.f.gcd(O).degree() == 0
            return self

        def __truediv__(self,v):
            return V(self.f*V(v).unit().f.invert(O))

        def __rtruediv__(self,v):
            return V(v)/self

    def prod(*xs):
        out = [V(1)]
        for ns in xs:
            r = [V(0) for _ in range(len(out)+len(ns)-1)]
            for i,v in enumerate(out):
                for j,w in enumerate(ns):
                    r[i+j] += v*w
            out = r
        return out

    def EC(f,b):
        o = V(0)
        for v in reversed(f):
            o = o*b+v
        return o

    def JC(f):
        out = [V(0)]+[v/(i+1) for i,v in enumerate(f)]
        out[0] = -EC(out,lo)
        return out

    def IC(f):
        return EC(JC(f),hi)

    return V,prod,JC,IC,EC


def centered_same_roles():
    x,u,z = symbols("x u z")
    a = S.Half
    y = x-a
    Q4 = 1008*y**4-280*y**2+15
    I = lambda f: Poly(f,x).integrate().eval(1)
    J = lambda f: Poly(f,x).integrate().as_expr()
    P = lambda f: Poly(f,u,domain=QQ)
    assert I(Q4)/Q4.subs(x,a) == QQ(64,225)
    p = 211
    for name,beta in (("STAR",4*u+1),("AP-third",u/2)):
        H = y**2*(y*y-u*u)*(y*y-beta*beta)
        d,n = (P(I(H*y**i)) for i in (0,2))
        L,R = y*(y-u)*(y-beta)*(y-z),y*(y+u)*(y+beta)*(y+z)
        f = Poly(I(R*J(L)),z)
        assert f.degree() == 2
        c0 = d*P(f.nth(0))+n*P(f.nth(2))
        c1 = d*P(f.nth(1))
        F = d*c0*c0-n*c1*c1
        guard = d*n*P(u*(u+a)*beta*(u*u-beta*beta))*(n-P(u*u)*d)*(n-P(beta*beta)*d)
        assert F.degree() == 20
        while (g := F.gcd(guard)).degree() > 0:
            F = F.exquo(g)
        F = F.monic()
        assert F.degree() == 16

        V,prod,JC,IC,EC = quotient_tools(F,p)

        U,B,half = V(u),V(beta),V(a)
        ga = U+half
        Z = -V(c0)/V(c1)
        assert not (V(d)*Z**2-V(n)).f
        dl = prod([-ga,V(1)],[-(half+B),V(1)],[-(half+Z),V(1)])
        dr = prod([ga-1,V(1)],[B-half,V(1)],[Z-half,V(1)])
        fl = prod([-half,V(1)],dr)
        q4 = [V(Poly(Q4,x).nth(i)) for i in range(5)]
        qs,qr,qa = (EC(q4,r) for r in (ga,half+B,half))
        old = (half+B)/ga
        g0 = ga**2/2
        if name == "STAR":
            star = lambda t:-1+2*t-t*t/2
            gr,gx = ga**2*star(old),ga**2*star(half/ga)
        else:
            t = old-1
            k,H,D = 1+2*t-t*t,-2+t+4*t*t-t**3,4*t**3-12*t*t+3*t+2
            gr,gx = ga**2*k/2,-ga**2*k*D/(2*H)
        g0.unit(); gr.unit(); gx.unit()

        T = (g0/U-gr/B)/(qs/(g0*U)-qr/(gr*B))
        C = ((g0+T*qs/g0)*B**2-(gr+T*qr/gr)*U**2)/(B**2-U**2)
        PP = T*qa
        Astar,Dstar = gx**2-C*gx/2,PP-C*gx/2
        j0,jq = IC(prod(fl,JC(dl))),IC(prod(fl,JC(q4)))
        lam = (EC(dl,half)*T*jq-Dstar*j0)/(Astar*j0)
        r1,r2 = (lam*Astar+Dstar)/lam,(Astar+lam*Dstar)/lam**2
        pooled = IC(prod(dl,dr))/(EC(dl,half)*EC(dr,half))
        Delta = (IC(q4)/qa)*PP/lam
        (gx*r1*(Delta-pooled*r2)-gx*r2*(Delta-pooled*r1)/lam).unit()
        print("Centered same",name,"projection 20 -> 16; all pivot and triple-cut units at",p)


def det(M):
    if len(M) == 1:
        return M[0][0]
    return sum((-1)**i*v*det([r[:i]+r[i+1:] for r in M[1:]])
               for i,v in enumerate(M[0]))


def split_rows(x,a,RX,left,right):
    def I(f):
        return sum((c/(i+1) for (i,),c in f.items()),RX.domain.zero)

    def J(f):
        return sum((RX({(i+1,):c/(i+1)}) for (i,),c in f.items()),RX.zero)

    pairs = [(l,r) for r in right for l in left]
    P = [[I(x**k*l*r) for l,r in pairs] for k in range(3)]
    P.append([I((x-a)*r*J(l)) for l,r in pairs])
    return P


def seeing_right(x,a,t):
    e = 1-t
    for r in (2-4*t-a,2*a+t-1,(1+a-t)/2):
        if r == t: # Actual centered AP-second sends the other label to the opposite endpoint.
            continue
        Q = (x-e)*(x-r)
        yield x*Q,-Q


def missing_star_heads():
    K = gauss_field()
    counts = [0,0]
    for centered in (False,True):
        T,t = ring("gamma",QQ if centered else K)
        RX,x = ring("X",T)
        a = T(QQ(1,2) if centered else K.unit)
        L = (x-a)*(x-t)
        left = (L*x*(x-4*t),L)
        right = list(seeing_right(x,a,t))
        assert len(right) == (2 if centered else 3)
        if not centered:
            D = x-1+t
            right.append((D*x*(x-(2-4*t)),D))
        for j,row in enumerate(right):
            P = split_rows(x,a,RX,left,row)
            common = det(P)
            assert common.degree() == ((12 if j == 0 else 13) if centered else
                                       (12 if j == 3 else 14))
            for ids in combinations(range(4),3):
                rows = [P[i] for i in ids]
                v = [(-1)**k * det([r[:k]+r[k+1:] for r in rows]) for k in range(4)]
                common = common.gcd(v[0]*v[3]-v[1]*v[2])
            assert common.degree() == 0
            counts[j == 3] += 1
    assert counts == [5,1]
    print("Mixed sighting STAR: five exact Segre gcds one; noncentral neither STAR/STAR: one")


def missing_ap_heads():
    p = 211
    Q4 = lambda v:126*v**4-252*v**3+154*v**2-28*v+1
    assert Q4(55)%p == 0 and (504*55**3-756*55**2+308*55-28)%p
    counts = [0,0]
    for a0 in (55,106):
        T,v,t = ring("gap,gamma",GF(p))
        RX,x = ring("X",T)
        a = T(a0)
        L = (x-a)*(x-t)*(x-t-v)*(x-t-2*v)
        right = list(seeing_right(x,a,t))
        assert len(right) == (2 if a0 == 106 else 3)
        D = x-1+t
        for missing,row in [(False,r) for r in right]+[(True,(D*x*(x-(2-4*t)),D))]:
            P = split_rows(x,a,RX,(L,),row)
            fs = [P[i][0]*P[j][1]-P[i][1]*P[j][0]
                  for i,j in combinations(range(4),2)]
            d = 9 if missing else 10
            assert all(f.degree(v) == 4 and max(map(sum,f.monoms())) <= d for f in fs)
            V = T.drop(t)
            w = V.gens[0]
            for f in (fs[0],fs[4]):
                top = V.from_dict({(i,):c for (i,j),c in f.items() if i+j==d})
                assert top and top.monic() == ((1+w)**2*(1+2*w)**2).monic()
            outer = [fs[0].resultant(f) for f in fs[1:]]
            assert outer[3].degree() == 8*d-24
            G = outer[3]
            for R in outer:
                G = G.gcd(R)
            assert G.degree() == 0
            counts[missing] += 1
    assert counts == [5,2]
    print("Missing AP at 211: five one-sighting (cap56) and two mixed neither (cap48), gcds one")


def centered_neither_star():
    y,u,A,B = symbols("y u A B")
    half = S.Half
    P = lambda f,v=u:Poly(f,v,domain=QQ)

    def J(f):
        p = Poly(f,y).integrate()
        return p.as_expr()-p.eval(-half)

    def I(f):
        return J(f).subs(y,half)

    L = (y-u)*(y*y-(4*u+1)*y+A)
    R = (y+u)*(y*y+(4*u+1)*y+B)
    p1,p2 = expand(I(y*y*L*R)),expand(I(y*R*J(y*L)))
    f,g = (Poly(p.subs(B,A),A) for p in (p1,p2))
    F = P(f.resultant(g)).monic()
    slope,constant = (P(g.nth(2)*f.nth(i)-f.nth(2)*g.nth(i)) for i in (1,0))
    assert F.degree() == 12 and F.gcd(slope).degree() == 0
    f0,g0 = (Poly(p.subs(u,-S.One/4),B) for p in (p1,p2))
    F0 = P(f0.resultant(g0),A).monic()
    assert F0.degree() == 2
    mod = 211
    for sym,old in ((True,F),(False,F0)):
        V,mul,J0,I0,E = quotient_tools(old,mod,-half,half)
        pY = lambda *cs:list(map(V,cs))
        if sym:
            v = V(u)
            b0 = b1 = -V(constant)/V(slope)
        else:
            v,b0 = V(-S.One/4),V(A)
            b1 = -V(f0.nth(0))/V(f0.nth(1))

        ga = v+half
        s = 4*v+1
        dl,dr = mul(pY(-v,1),pY(b0,-s,1)),mul(pY(v,1),pY(b1,s,1))
        q4 = pY(15,0,-280,0,1008)

        def fourth(b):
            k = (b+s/2+S.One/4)/ga**2-2

            def Bp(y):
                x = (y+half)/ga
                return (4*(1+(x-1)/k)+x-9)/3

            c,e = Bp(0),Bp(1)-Bp(0)
            (c*c+c*e*s+e*e*b).unit()
            return c.unit()  # The true fourth at physical clock 1/2.

        BA = fourth(b0)
        fourth(b1)
        if sym:
            U = pY(-ga**2+ga-S.One/8,2*ga-half,-half)

            def rem(f):
                r = f[:]
                while len(r) >= 4:
                    a = r.pop()
                    for i,c in enumerate(dl[:-1],len(r)-3):
                        r[i] -= a*c
                return r

            det([rem(mul(U,U)),rem(q4),rem([V(0)]+U)]).unit()
        else:
            z0,za,zb = v*v,-b0,-b1
            U0,Ua,Ub = (S.One/16-z/2 for z in (z0,za,zb))
            Q = lambda z:15-280*z+1008*z*z
            T = U0**2/Q(z0)
            E0,Ea,Eb = (T*Q(z)/g for z,g in zip((z0,za,zb),(U0,Ua,Ub)))
            ell = lambda z:E0+(Ea-E0)*(z-z0)/(za-z0)
            k = (Ub-ell(zb))/(Ub-Eb)
            p = T/k
            S0 = S.One/16+ell(V(0))/k
            x = half/ga
            g = ga**2*(1-3*x+3*x*x/2-x**3/6)/BA
            R1 = g*g-S0*g+15*p
            fl = [V(0)]+dr
            (R1*I0(mul(fl,J0(dl)))-dl[0]*p*I0(mul(fl,J0(q4)))).unit()
    print("Centered neither STAR/STAR: degree12 mirror and degree2 gamma=1/4 units at 211")


def neither_ap_mirror():
    y,u,A = symbols("Y u A")
    half = S.Half
    p = (2*A*A+u*A-u*u)/9
    L,R = (y-u)*(y*y-A*y+p),(y+u)*(y*y+A*y+p)

    def J(f):
        z = Poly(f,y).integrate()
        return z.as_expr()-z.eval(-half)

    def I(f):
        return J(f).subs(y,half)

    for centered in (False,True):
        f = Poly(I(y*y*L*R),A)
        g = Poly(I(y*R*J(y*L)) if centered else I(L*R),A)
        sr = f.subresultants(g)
        assert f.degree() == g.degree() == 4 and sr[-2].degree() == 1
        F = Poly(sr[-1].nth(0),u,domain=QQ).monic()
        c0,c1 = (Poly(sr[-2].nth(i),u,domain=QQ) for i in (0,1))
        assert F.degree() == 24 and F.gcd(c1).degree() == 0
        V,M,J0,I0,E = quotient_tools(F,211,-half,half)
        Y,K = V(u),-V(c0)/V(c1)
        C = (2*K*K+Y*K-Y*Y)/9
        DL,DR = M([-Y,V(1)],[C,-K,V(1)]),M([Y,V(1)],[C,K,V(1)])
        if not centered:
            a = V(55)-half
            assert not (1008*a**4-280*a*a+15).f
            I0(M(M([-a,V(1)],DR),J0(M([-a,V(1)],DL)))).unit()
            print("Both missing AP, noncentral mirror: degree24 causal unit at 211")
            continue
        ga = Y+half
        v = (K-2*Y)/(3*ga)
        k,H = 1+2*v-v*v,-2+v+4*v*v-v**3
        d = (3*v-2)/H
        U = [-1+d*(1+v),2-d*(2+v),d-half]

        def B(z):
            h = 1+(z-1)/k
            return h-1-U[1]-U[2]*2*(z+h)/3

        for z in (V(1),1+v,1+2*v,half/ga):
            B(z).unit()
        phys = [ga**2*U[0]+ga*U[1]/2+U[2]/4,ga*U[1]+U[2],U[2]]
        q4 = list(map(V,(15,0,-280,0,1008)))

        def rem(f):
            r = f[:]
            while len(r) >= 4:
                a = r.pop()
                for i,b in enumerate(DL[:-1],len(r)-3):
                    r[i] -= a*b
            return r

        det([rem(M(phys,phys)),rem(q4),rem([V(0)]+phys)]).unit()
        print("Both missing AP, centered mirror: degree24 fourth and signed unit at 211")


def neither_ap_skew():
    K = gauss_field()
    T,s,u = ring("sum,u",K)
    a = T(K.unit)-QQ(1,2)
    c = QQ(5,18)-a*a
    m = (9*c-u*u)/2
    moments = lambda j:T(QQ(1,2**(2*j)*(2*j+1)))
    L = [moments(j+1)-u*u*moments(j) for j in range(4)]
    E = (2*s*s+u*s-2*u*u-13*m)/9
    G = (4*m*m+2*u*m*s-2*u*u*s*s+5*u*u*m-u**3*s+u**4)/81
    A0 = L[2]+E*L[1]+G*L[0]
    A1 = L[3]+E*L[2]+G*L[1]
    ell = L[2]-c*L[1]
    f = A1-a*a*A0
    g = (s*s-4*m)*ell*ell-a*a*A0*A0
    T0 = T.drop(s)

    def co(f,i):
        return T0.from_dict({(j,):v for (k,j),v in f.items() if k == i})

    sr = f.subresultants(g)
    assert f.degree(s) == 2 and g.degree(s) == 4 and sr[-2].degree(s) == 1
    O = co(sr[-1],0).monic()
    c0,c1 = (co(sr[-2],i) for i in (0,1))
    assert O.degree() == 32 and O.gcd(c1).degree() == 0
    root,p = 55,211
    assert (126*root**4-252*root**3+154*root*root-28*root+1)%p == 0
    z = symbols("u")

    def red(f):
        out = {}
        for k,v in f.items():
            r = 0
            for q in v.to_list():
                r = (r*root+int(q.numerator)*pow(int(q.denominator),-1,p))%p
            out[k] = r
        return Poly.from_dict(out,z,modulus=p)

    V,M,J0,I0,EV = quotient_tools(red(O),p,-S.Half,S.Half)
    u,a = V(z),V(root)-S.Half
    ss = -V(red(c0))/V(red(c1))

    def recover(f):
        return EV([V(red(co(f,i))) for i in range(f.degree(0)+1)],ss)

    assert not recover(f).f and not recover(g).f
    zz = a*recover(A0)/recover(ell)
    A,B = (ss-zz)/2,(ss+zz)/2
    C,D = ((2*b*b+u*b-u*u)/9 for b in (A,B))
    L = M([-a,V(1)],[-u,V(1)],[C,-A,V(1)])
    R = M([-a,V(1)],[u,V(1)],[D,B,V(1)])
    I0(M(R,J0(L))).unit()
    print("Both missing AP, noncentral skew: degree32 causal unit at 211")


def triple_endpoint_mirror_star():
    y,p,r = symbols("Y p r")
    h = S.Half
    P = lambda f:Poly(f,p,domain=QQ)

    def J(f):
        g = Poly(f,y).integrate()
        return g.as_expr()-g.eval(-h)

    def I(f):
        return J(f).subs(y,h)

    Q = (y*y-y+p)*(y*y+y+p)
    D,N = (P(I(y**j*Q)) for j in (2,4))
    DL,DR = (y*y-y+p)*(y-r),(y*y+y+p)*(y+r)
    f = Poly(I(y*DR*J(y*DL)),r)
    c0,c1 = D*P(f.nth(0))+N*P(f.nth(2)),D*P(f.nth(1))
    F = D*c0*c0-N*c1*c1
    assert F.degree() == 10
    while (d := F.gcd(D)).degree() > 0:
        F = F.exquo(d)
    F = F.monic()
    assert F.degree() == 8 and F.gcd(c1).degree() == 0
    V,M,J0,I0,E = quotient_tools(F,211,-h,h)
    q = V(p)
    r0 = -V(c0)/V(c1)
    assert not (V(D)*r0*r0-V(N)).f
    L,R = M([q,V(-1),V(1)],[-r0,V(1)]),M([q,V(1),V(1)],[r0,V(1)])
    fl = [V(0)]+R
    Q4 = list(map(V,(15,0,-280,0,1008)))
    a,b = 728-2016*q,1008*q*q-728*q+15
    g = S.One/8+q/2
    T = g*g/b
    C = 2*g+T*a*q/g
    g0 = V(S.One/8)
    A,E0 = g0*g0-C*g0/2,15*T-C*g0/2
    j0,jq = I0(M(fl,J0(L))),I0(M(fl,J0(Q4)))
    k = (L[0]*T*jq-E0*j0)/(A*j0)
    r1,r2 = (k*A+E0)/k,(A+k*E0)/k**2
    mass = I0(M(L,R))/(L[0]*R[0])
    delta = I0(Q4)*T/k
    (g0*r1*(delta-mass*r2)-g0*r2*(delta-mass*r1)/k).unit()
    print("Triple endpoints, mirror STAR: degree10 -> 8, endpoint triple unit at 211")


def triple_endpoint_nonmirror_star():
    from itertools import permutations
    from sympy import Matrix, cancel, fraction, resultant

    y,a,s,t,z,d = symbols("Y a s t z d")
    h = S.Half
    H = a-S(13)/18
    pp,qq = (a+s*H)/2,(a-s*H)/2
    vv,ww = (s+t)/2,(s-t)/2
    DL,DR = (y*y-y+pp)*(y-vv),(y*y+y+qq)*(y-ww)
    dv = ((a*a-z*H*H)/4-S(5)/336)/H

    def J(f):
        q = Poly(f,y).integrate()
        return q.as_expr()-q.eval(-h)

    def I(f):
        return J(f).subs(y,h)

    def reduce_even(f):
        fs = Poly(f,s,t).terms()
        assert all(i%2 == 0 for (i,j),c in fs)
        return cancel(sum(c*z**(i//2)*(z-4*d)**(j//2)*t**(j%2)
                          for (i,j),c in fs).subs(d,dv))

    pure = reduce_even(I(y*y*DL*DR))
    paired = Poly(reduce_even(I(y*DR*J(y*DL))),t)
    assert paired.degree() == 1
    f0,f1 = (cancel(paired.nth(i)) for i in range(2))
    norm = cancel(f0*f0-(z-4*dv)*f1*f1)
    F,G = (Poly(fraction(g)[0],z) for g in (pure,norm))
    assert (F.degree(),G.degree()) == (2,3)
    outer = Poly(resultant(F.as_expr(),G.as_expr(),z),a,domain=QQ)
    assert outer.degree() == 20
    O = outer.exquo(Poly(18*a-13,a,domain=QQ)**12).monic()
    assert O.degree() == 8
    line = G.prem(F)
    assert line.degree() == 1

    prime = 211
    V,*_ = quotient_tools(O,prime)
    A,Z = V(a),-V(line.nth(0))/V(line.nth(1))

    def col(c):
        return Matrix([int(c.f.nth(i)) for i in range(8)])

    base = Matrix.hstack(*(col(Z**i) for i in range(8))).inv_mod(prime)
    old_coords,next_power = base*col(A),base*col(Z**8)
    Om = Poly(s**16-sum(next_power[i]*s**(2*i) for i in range(8)),
              s,modulus=prime)
    V,M,J0,I0,_ = quotient_tools(Om,prime,-h,h)
    ss,zz = V(s),V(s*s)
    aa = V(sum(old_coords[i]*s**(2*i) for i in range(8)))

    def evaluate(f):
        def polynomial(p):
            return sum((V(c)*aa**i*zz**j for (i,j),c in
                        Poly(p,a,z,domain=QQ).terms()),V(0))
        n,d = fraction(f)
        return polynomial(n)/polynomial(d)

    tt = -evaluate(f0)/evaluate(f1)
    assert not evaluate(pure).f and not evaluate(norm).f
    assert not (tt*tt-zz+4*evaluate(cancel(dv))).f
    HH = aa-S(13)/18
    p,q = (aa+ss*HH)/2,(aa-ss*HH)/2
    v,w = (ss+tt)/2,(ss-tt)/2
    L,R = M([p,V(-1),V(1)],[-v,V(1)]),M([q,V(1),V(1)],[-w,V(1)])
    FL,FR = [V(0)]+R,[V(0)]+L
    assert not I0(M(FL,J0(FR))).f

    Q4 = list(map(V,(15,0,-280,0,1008)))
    iq = I0(Q4)
    omega = L[0]*I0(M(FL,J0(Q4)))/I0(M(FL,J0(L)))
    mass = I0(M(L,R))/(L[0]*R[0])
    g0 = V(S.One/8)
    gp,gq = g0+p/2,g0+q/2

    def A4(p):
        return 728-2016*p

    def B4(p):
        return 1008*p*p-728*p+15

    vstar = (15-omega)/g0
    d0,d1 = B4(p)/gp,A4(p)/gp
    eta = (vstar-d0)/p
    v0,v1 = d0+eta*(p-q),d1-2*eta
    q0,q1 = B4(q)/gq,-A4(q)/gq
    Hk = [-v1,q1]   # inverse physical scale b, affine in k
    C = M([-gq,gq],Hk)
    C[1] += v0
    C[2] -= q0
    r2 = M([g0*g0,-g0*g0],Hk)
    r2[1] -= 15-omega
    r2[2] += 15
    E = M(r2,[-(iq-mass*omega),-mass*omega])
    E[3] += iq*omega

    rows = [[V(0)]*i+f+[V(0)]*(5-len(f)-i)
            for f,n in ((C,3),(E,2)) for i in range(n)]

    def signed_term(p):
        x = V((-1)**sum(p[i] > p[j] for i in range(5) for j in range(i+1,5)))
        for i,j in enumerate(p):
            x *= rows[i][j]
        return x

    det = sum(map(signed_term,permutations(range(5))),V(0)).unit()
    assert det.f.degree() == 15 and det.f.nth(0)%prime == 81
    print("Triple endpoints, nonmirror STAR: degree20 -> 8, rank16 signed unit at 211")


def triple_endpoint_mixed_star_ap():
    from sympy import resultant

    y,u,p,r,w,s,d = symbols("Y u p r w s d")
    h = S.Half
    KL,KR = y*y-y+p,(y+u)*(y+2*u)

    def J(f):
        q = Poly(f,y).integrate()
        return q.as_expr()-q.eval(-h)

    def I(f):
        return J(f).subs(y,h)

    pure = [expand(I(y**i*KL*KR*(y*y-s*y+d))) for i in (1,2,3)]
    rows = [[f.coeff(s),f.coeff(d),f.subs({s:0,d:0})] for f in pure]
    (a,b,c),(i,j,k) = rows[0],rows[2]
    lam,sn,dn = a*j-b*i,b*k-c*j,c*i-a*k
    odd = Poly(resultant(lam,sn,p),u,domain=QQ)
    Q4 = lambda z: 1008*z**4-280*z*z+15
    known = Poly(u*(3*u-1)*Q4(u)*Q4(2*u),u,domain=QQ)
    assert odd.monic() == (known*Poly(u*(3*u-1),u,domain=QQ)).monic()

    paired = Poly(I(y*KR*(y-w)*J(y*KL*(y-r))),r,w)
    c00,c10,c01,c11 = (paired.coeff_monomial(m) for m in (1,r,w,r*w))
    N = c00*lam+(c10+c01)*sn/2+c11*dn
    B = (c10-c01)/2
    F,G = Poly(det(rows),p),Poly(N*N-(sn*sn-4*dn*lam)*B*B,p)
    assert (F.degree(),G.degree()) == (3,6)
    z0,z1 = S.One/3,S(2)/9
    special = [Poly(f.as_expr().subs(u,z0),p,domain=QQ) for f in (F,G)]
    assert special[0].gcd(special[1]).monic() == Poly(p-z1,p,domain=QQ)
    sp0,sp1 = [f.subs({u:z0,p:z1}) for f in pure[:2]]
    assert sp0 == 65*s/108864 and sp1 == -(1300*d+411)/2177280
    spJ = Poly(paired.as_expr().subs({u:z0,p:z1,w:-r}),r,domain=QQ)
    assert spJ.gcd(Poly(r*r-S(411)/1300,r,domain=QQ)).degree() == 0

    sr = F.subresultants(G)
    outer = Poly(sr[-1].nth(0),u,domain=QQ)
    line = sr[-2]
    assert outer.degree() == 68 and line.degree() == 1
    O = outer.exquo(known**2).monic()
    assert O.degree() == 48 and O.gcd(known).degree() == 0

    prime = 211
    V,M,J0,I0,E = quotient_tools(O,prime,-h,h)
    u0,p0 = V(u),-V(line.nth(0))/V(line.nth(1))

    def ev(f):
        return E([V(c) for c in reversed(Poly(f,p).all_coeffs())],p0)

    delta = ev(lam)
    ss,dd = ev(sn)/delta,ev(dn)/delta
    tt = -ev(N)/(delta*ev(B))
    r0,w0 = (ss+tt)/2,(ss-tt)/2
    assert not (r0*w0-dd).f and not ev(F.as_expr()).f
    SL,AR = M([p0,V(-1),V(1)],[-r0,V(1)]),M([u0,V(1)],[2*u0,V(1)],[-w0,V(1)])
    g0 = V(S.One/8)
    rho = 2*u0
    theta = (3*rho-2)/(-2+rho+4*rho*rho-rho**3)
    US,UA = [g0,V(h),V(-h)],[g0,h-rho*theta/2,theta-h]
    Q = list(map(V,(15,0,-280,0,1008)))
    iq = I0(Q)

    def reflect(f):
        return [(-1)**(j+1)*x for j,x in enumerate(f)]

    def rem(f,g):
        out = f[:]
        while len(out) >= len(g):
            q = out.pop()
            for i,c in enumerate(g[:-1],len(out)-len(g)+1):
                out[i] -= q*c
        return out

    def sub(f,g):
        assert len(f) == len(g)
        return [a-b for a,b in zip(f,g)]

    values = []
    for ap_right,L,R,UL,UR in ((True,SL,AR,US,UA),
                                (False,reflect(AR),reflect(SL),UA,US)):
        FL,FR = [V(0)]+R,[V(0)]+L
        assert not I0(M(FL,J0(FR))).f
        omega = L[0]*I0(M(FL,J0(Q)))/I0(M(FL,J0(L)))
        mass = I0(M(L,R))/(L[0]*R[0])
        if ap_right:
            HL,HR = [p0,V(-1),V(1)],[2*u0*u0,3*u0,V(1)]
            vl = [c/(g0+p0/2) for c in rem(Q,HL)]
        else:
            HL,HR = [2*u0*u0,-3*u0,V(1)],[p0,V(1),V(1)]
            d1,d2 = (E(Q,t)/E(UL,t) for t in (u0,2*u0))
            vl = [2*d1-d2,(d2-d1)/u0]
        eta = ((15-omega)/g0-vl[0])/HL[0]
        vv = [vl[0]+eta*HL[0],vl[1]+eta*HL[1],eta]

        gr = [(-1)**i*c for i,c in enumerate(UR)]
        mx,my,mz,mq = (rem(f,HR) for f in (M(UL,gr),M(gr,gr),M(vv,gr),Q))
        rows = [([-b,a],[V(0),c,-q]) for a,b,c,q in zip(mx,my,mz,mq)]
        ht = [iq-mass*omega,mass*omega]
        ea = M([-g0*g0,g0*g0],ht)
        eb = M([V(0),15-omega,V(-15)],ht)
        eb[3] += omega*iq
        (c0,c1),(d0,d1) = rows
        f,g = sub(M(c0,d1),M(c1,d0)),sub(M(c0,eb),M(c1,ea))
        assert not f[0].f and not g[0].f
        f,g = f[1:],g[1:]
        assert (len(f),len(g)) == (3,4)
        res = det([[V(0)]*j+a+[V(0)]*(5-len(a)-j)
                   for a,n in ((f,3),(g,2)) for j in range(n)]).unit()
        values.append((res.f.degree(),int(res.f.nth(0))%prime))
    print("Triple endpoints, mixed STAR/AP: degree68 -> 48, two signed units at 211",values)


if __name__ == "__main__":
    middle_moment_gcds()
    centered_same_roles()
    if "--missing-heads" in argv[1:]:
        missing_star_heads()
        missing_ap_heads()
        centered_neither_star()
    if "--both-ap-neither" in argv[1:]:
        neither_ap_mirror()
        neither_ap_skew()
    if "--endpoint-triple-mirror-star" in argv[1:]:
        triple_endpoint_mirror_star()
    if "--endpoint-triple-nonmirror-star" in argv[1:]:
        triple_endpoint_nonmirror_star()
    if "--endpoint-triple-mixed-star-ap" in argv[1:]:
        triple_endpoint_mixed_star_ap()
