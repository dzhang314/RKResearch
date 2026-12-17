def two_or_three_ordinary_first():
    from sympy import Poly, QQ, ZZ, cancel, fraction, integrate, resultant, symbols

    A, X = symbols("A X")
    K = lambda v: v*v-4*A*v/5+A*A/10
    J = lambda f: integrate(f, X)
    def num(f):
        n = Poly(fraction(cancel(f))[0], A, domain=QQ)
        return n.primitive()[1].clear_denoms()[1].set_domain(ZZ)

    rows = []
    for mode,y,z,s in (("STAR",A,4-A,4-A), ("AP2",A,2*A-1,2*A-1),
                       ("AP3",(A+1)/2,A,(A+1)/2)):
        u = y-1
        k,H = 1+2*u-u*u, -2+u+4*u*u-u**3
        U = 2*X-1-X*X/2
        if mode != "STAR":
            U += (3*u-2)*(X-1)*(X-y)/H
        U = Poly(cancel(U), X)
        h = 1+(X-1)/k
        B = h-1-U.nth(1)-2*U.nth(2)*(X+h)/3
        m = J(U.as_expr())-U.as_expr()
        d = (X-A)*(X-1)*(X-s)
        v = cancel(J(X*d).subs(X,A)/J(d).subs(X,A))
        C, R, F = (num(p) for p in (K(s)-2*U.eval(s)*K(1), B.subs(X,A),
                          B.subs(X,v)*K(v)-2*K(1)*m.subs(X,v)))
        assert C.gcd(R).degree()==C.gcd(F).degree()==0
        f,g,h = (Poly(t,A,modulus=11) for t in (C,R,F))
        assert tuple(t.degree() for t in (C,R,F)) == tuple(t.degree() for t in (f,g,h))
        rows.append((mode, *(t.degree() for t in (f,g,h)),
                     int(resultant(f,g))%11, int(resultant(f,h))%11))
    assert rows == [("STAR",4,3,13,6,7),("AP2",7,6,16,10,1),("AP3",4,3,16,4,5)]
    for row in rows:
        print(*row)


def all_three_ordinary_first():
    from sympy import Matrix, Poly, QQ, cancel, fraction, integrate, symbols

    u, x = symbols("u x")
    P = lambda a: Poly(a, u, domain=QQ)
    C = P(4*u**3-12*u**2-3*u+6).monic()

    def red(f):
        n,d = map(P,fraction(cancel(f)))
        assert C.gcd(d).degree()==0
        return (n*d.invert(C)).rem(C).as_expr()

    def rp(f):
        return sum(red(c)*x**j for (j,),c in Poly(f,x).terms())

    ev = lambda f,t: red(f.subs(x,t))
    J = lambda f: rp(integrate(f,x))
    unit = lambda f: C.gcd(P(red(f))).degree()==0
    y,z = 1+u,1+2*u
    clock = (1,y,z)
    H,k = -2+u+4*u*u-u**3,1+2*u-u*u
    assert all(unit(a) for a in (u,H,k,u-1,u-2))
    U = rp(2*x-1-x*x/2+(3*u-2)*(x-1)*(x-y)/H)
    A = red(-5*U.coeff(x,1)/(4*U.coeff(x,2)))
    assert A==2*u+3 and unit(A)
    T = (x-1)*(x-y)*(x-z)
    g = [ev(U,t) for t in clock]
    assert unit(ev(T,A)) and all(unit(b) for b in g)
    t = red(2*u*(3*u-2)/H)
    L = Matrix([[1,0,0],[u,1,0],[2*u-t,t,1]])
    read = L*Matrix([a**3 for a in clock])-Matrix([a**4/4 for a in clock])
    Pe = 0
    for i,a in enumerate(clock):
        j,h = [j for j in range(3) if j!=i]
        b,d = clock[j],clock[h]
        Pe += red(read[i]/(g[i]*(a-b)*(a-d)))*(x-b)*(x-d)
    Pe = rp(Pe)
    h = rp(1+(x-1)/k)
    D = rp(2*(x+h)/3)
    B = rp(h-1-U.coeff(x,1)-U.coeff(x,2)*D)
    m = rp(J(U)-U)
    UA,BA,TA = (ev(f,A) for f in (U,B,T))
    c = red(ev(m,A)/BA)
    delta = red(c-UA)
    assert all(unit(a) for a in (BA,c,delta))
    S = Poly(x**3-T,x)
    Ce = rp(S.nth(1)+S.nth(2)*D-Pe)
    e4 = ev(T-J(T)+c*Ce,A)
    assert unit(e4)
    b = red(UA-c+c*delta*(ev(Ce,A)+BA*TA/delta)/e4)
    assert red(b+2*u**2-10*u+P(11).as_expr()/2)==0
    assert unit(b-c)
    sigma = red((b-UA)*(c-UA)/TA)
    p = rp((b+c-UA)*U+sigma*T)
    cut = red(ev(J(p),A)-b*c)
    assert red(cut-(9276*u**2-35382*u+21531)/1291)==0
    assert C.resultant(P(cut))==P(49275).as_expr()/1291 and unit(cut)
    print("AP456: cubic, true repeated fifth, supported sixth; resultant",C.resultant(P(cut)))


if __name__ == "__main__":
    two_or_three_ordinary_first()
    all_three_ordinary_first()
