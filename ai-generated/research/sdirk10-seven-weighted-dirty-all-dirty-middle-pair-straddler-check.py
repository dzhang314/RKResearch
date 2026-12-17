"""Exact no-straddler cuts when the two heads both see the Gaussian triple."""
from sympy import AlgebraicNumber, Dummy, Poly, QQ, S, symbols
from sympy.polys.rings import ring


def middle_moment_gcds():
    a0 = symbols("a")
    quartic = Poly(126*a0**4-252*a0**3+154*a0**2-28*a0+1,a0,domain=QQ)
    assert quartic.is_irreducible
    assert (quartic*Poly(2*a0-1,a0)).as_expr() == (
        252*a0**5-630*a0**4+560*a0**3-210*a0*a0+30*a0-1
    )
    K = QQ.algebraic_field(AlgebraicNumber((quartic,Dummy("a"))))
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

        def red(f):
            f = f if isinstance(f,Poly) else P(f)
            return Poly.from_dict({t:int(c.p)*pow(int(c.q),-1,p)%p for t,c in f.terms()},
                                  u,modulus=p)

        O = red(F)
        assert O.degree() == 16 and O.LC() == 1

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

        def JC(f):
            return [V(0)]+[v/(i+1) for i,v in enumerate(f)]

        def IC(f):
            return sum(v/(i+1) for i,v in enumerate(f))

        def EC(f,b):
            o = V(0)
            for v in reversed(f):
                o = o*b+v
            return o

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


if __name__ == "__main__":
    middle_moment_gcds()
    centered_same_roles()
