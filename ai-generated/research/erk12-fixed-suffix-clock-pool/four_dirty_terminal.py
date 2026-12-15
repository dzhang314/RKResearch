"""Exact scalar checks for the four-dirty, nonzero-debut ERK12 leaf (SymPy)."""

from math import prod

import sympy as s
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy.polys.rings import ring


def D5(t):
    return 132*t**5-330*t**4+300*t**3-120*t**2+20*t-1


def Ra(a, t):
    return (((132*t+132*a-330)*t+132*a*a-330*a+300)*t
            +132*a**3-330*a*a+300*a-120)*t+132*a**4-330*a**3+300*a*a-120*a+20


def tau(r):
    return 6*r*r-15*r+10


def gamma(r, r0, d1, d2):
    t = tau(r)
    return (1+r*t)*r0+r*r*((t+1)*d1+(t+r)*d2)


def prior(r, z):
    return (12*(r-1)**2*z**3+(-18*r**3+15*r*r+25*r-23)*z*z
            +(36*r**3-65*r*r+21*r+10)*z-r*(18*r*r-37*r+20))


def p3(r):
    return 18*r**3-39*r*r+25*r-3


def decl_roots(p, expected):
    roots = [a for a in range(p) if D5(a) % p == 0]
    assert roots == expected and 132 % p and len(roots) == 5
    return roots


def trace_identities():
    X, r, z, q = s.symbols("X r z q")
    half = s.Rational(1, 2)
    J = lambda f: s.integrate(f, X).expand()
    U = J(X*(X-1)*(X-r)*(X-half))
    assert U.subs(X, 1) == -s.Rational(1, 120)
    assert s.expand(U.subs(X, half)+(30*r-7)/1920) == 0
    H = X*(X-1)*(X-r)*(X-z)
    f, g = J(H), J(X*H)
    div = lambda h: s.Poly(h, X).exquo(s.Poly(X**2, X))
    def pre(fns):
        return s.factor(s.Matrix([[div(h).eval(t) for h in fns] for t in (1, r, z)]).det())
    c = -r*(z-r)*(r-1)*(z-1)/43200
    K = prior(r, z)
    assert s.cancel(pre([J(U), f, g])-z*c*K) == 0
    C = s.Poly(s.cancel(pre([(X-q)*U, f, g])/c), q, z, r)
    assert C.degree(q) == 1
    A, B, D = 1+r*tau(r), -r*(tau(r)+1), r*(tau(r)+r)
    assert s.expand(B*B-A*D+r*(r-1)**2*tau(r)) == 0
    cross = A*q*z+B*(q+z)+D
    hull = s.Poly((X-1)*(X-r)*(X-z)*(X-q), X)
    def fourth(fns):
        return s.factor(s.Matrix([[div(h).rem(hull).nth(j) for j in range(4)]
                                  for h in fns]).det())
    scale = r*(2*z-1)*cross/172800
    assert s.cancel(fourth([J(U), f, g, U])-scale) == 0
    assert s.cancel(fourth([J(U), f, g, (X-q)*U])-(z-q)*scale) == 0
    assert s.cancel(fourth([U, X*U, f, g])+scale) == 0

    Ct = s.Poly(s.cancel((A*z+B)*C.as_expr().subs(q, -(B*z+D)/(A*z+B))), z, r)
    P4 = 24*r**4-83*r**3+102*r*r-51*r+10
    assert s.expand(s.resultant(Ct.as_expr(), K, z)
                    +54000*r*r*(r-1)**14*tau(r)**3*p3(r)*P4) == 0
    assert s.expand(P4-24*(r*r-83*r/48+half)**2-599*r*r/96+19*r/2-4) == 0
    m = s.Poly(p3(r), r, domain=s.QQ).monic()
    assert m.is_irreducible and s.expand(4*K.subs(z, half)+p3(r)) == 0
    K3 = MonogenicFiniteExtension(m)
    S, Z = ring("Z", K3)
    def over_cubic(h):
        return sum((Z**j*K3.convert(s.rem(v, m.as_expr(), r))
                    for (j,), v in s.Poly(h, z).terms()), S.zero)
    u, v = over_cubic(K), over_cubic(Ct.as_expr())
    while v:
        v *= K3.one/v.LC
        u, v = v, u.rem(v)
    assert u == Z-K3.convert(half)
    print("exact fourth-read determinants and prior-rank gcd Z-1/2: PASS")


def coeff(f, x, j):
    i = f.ring.gens.index(x)
    return f.ring({m[:i]+(0,)+m[i+1:]: c for m, c in f.items() if m[i] == j})


def universal_banks():
    S, a, x, r = ring("a,x,r", s.ZZ)
    r0, P = Ra(a, 0), Ra(a, x)
    L = 132*x**4-6*P
    F = (Ra(a, r*x)-r*r*tau(r)*P).exquo(r-1)
    d1 = (132*a-330)*x**3+132*(1+r)*x**4-(6*r+21)*P
    d2 = 132*x**4+24*P
    G = gamma(r, r0, d1, d2)
    assert F.degree(r) == 3 and coeff(F, r, 3) == L
    assert G.degree(r) == 5 and coeff(G, r, 5) == 6*L
    B = x**3*(132*a-330+330*x)
    FL = B*r*r-(r0+x*coeff(P, x, 1))*r-r0
    assert a*r0 == D5(a)+1
    assert 2*(F-FL) == L*(2*r**3-3*r*r)
    assert 2*(d1-x**3*(132*a-330-330*x)) == L*(2*r+7)
    assert d2-660*x**4 == -4*L

    S1, rr, aa, xx = ring("r,a,x", s.ZZ)
    Fr, Gr = F.set_ring(S1), G.set_ring(S1)
    res = Fr.resultant(Gr)
    m = res.exquo((x**3*L**2).drop(r).set_ring(res.ring))
    sub, = [f for f in Fr.subresultants(Gr) if f.degree(rr) == 1]

    Q, a_q, x_q, _ = ring("a,x,r", s.QQ)
    numerator = (7*Ra(a_q, x_q)+8*Ra(a_q, x_q/2)).set_ring(S)
    denominator = 30*P
    C3 = (denominator-2*numerator).exquo(12*x)
    assert C3.degree(x) == 3
    cleared = sum((coeff(F, r, j)*numerator**j*denominator**(3-j) for j in range(4)), S.zero)
    mh = cleared.exquo(864*x*C3).drop(r)
    assert m.degree(res.ring.gens[1]) == mh.degree(mh.ring.gens[1]) == 12
    print("exact universal regular and half locators (degree 12): PASS")
    return tuple(f.as_expr() for f in (L, F, G, d1, d2, m, sub, mh, numerator, denominator))


def leading_zero(roots):
    p = 43
    x = s.Symbol("x")
    A, z, r, X = ring("z,r,x", s.GF(p))
    S, r1, Y = ring("r,x", s.GF(p))
    K = prior(r, z)
    table = []
    for a in roots:
        R0 = Ra(a, 0)
        L = s.Poly(132*x**4-6*Ra(a, x), x, modulus=p)
        assert L.degree() == 4 and int(L.LC()) % p == -660 % p and L.TC()
        L = L.monic()
        norm = lambda f: int(L.resultant(s.Poly(f.as_expr(), x, modulus=p))) % p
        B = Y**3*(132*a-330+330*Y)
        F = B*r1*r1-(R0+(132*a**3-330*a*a+300*a-120)*Y)*r1-R0
        d1, d2 = Y**3*(132*a-330-330*Y), 660*Y**4
        H = r1*(d2+2*d1)+4*R0
        C = (r*(660*X**4*z*z+X**3*(132*a-330-330*X)*z)+R0).resultant(K).set_ring(S)
        table.append([norm(B), norm(F.resultant(H)), norm(F.resultant(C)),
                      norm(F.resultant(gamma(r1, R0, d1, d2)))])
    cols = list(zip(*table))
    assert cols == [(3,16,42,2,35), (28,12,1,16,38), (29,16,42,37,32), (23,17,12,33,14)]
    assert all(all(col) for col in cols)
    print("leading-zero norm products mod 43:", [prod(col) % p for col in cols])


def terminal_bank(roots, data, half):
    p = 181
    a, x, r = s.symbols("a x r")
    L, F, G, d1, d2, m0, S1, mh, N, D = data
    rows = []
    PX = lambda f: s.Poly(f, x, modulus=p)
    PR = lambda f: s.Poly(f, r, domain=s.GF(p).poly_ring(x))
    for a0 in roots:
        specialize = lambda f: f.subs(a, a0)
        R0 = Ra(a0, 0)
        assert a0*R0 % p == 1
        m_raw = PX(specialize(mh if half else m0))
        assert m_raw.degree() == 12
        m = m_raw.monic()
        keep = [PX(x), PX(Ra(a0, x))]
        Fr = PR(specialize(F))
        if half:
            nr, dr = specialize(N), specialize(D)
        else:
            Gr = PR(specialize(G))
            lm = PX(specialize(L))
            assert Fr.degree() == 3 and Gr.degree() == 5
            assert PX(Fr.resultant(Gr)).exquo(PX(x**3)*lm**2) == m_raw
            sub, = [f for f in Fr.subresultants(Gr) if f.degree() == 1]
            assert sub == PR(specialize(S1))
            nr, dr = -sub.nth(0), sub.nth(1)
            keep.append(lm)
        assert all(s.gcd(m, g).degree() == 0 for g in keep)
        K = MonogenicFiniteExtension(m)
        S, Z = ring("Z", K)
        xe, one = K.generator, K.one
        row = [a0, int(m_raw.LC()) % p]
        def unit(v):
            n = int(m.resultant(PX(K.to_sympy(v)))) % p
            assert n
            row.append(n)
            return v
        re = unit(K.convert(nr)/unit(K.convert(dr)))
        def ev(f):
            v = K.zero
            for c in s.Poly(specialize(f), r).all_coeffs():
                v = v*re+K.convert(c)
            return v
        assert not ev(F) and (half or not ev(G))
        e1, e2, e0 = ev(d1), unit(ev(d2)), K.convert(R0)/re
        if half:
            z = one/K.convert(2)
            assert not (e2*z*z+e1*z+e0)
            unit(2*e0/e2)
            unit(p3(re))

        d1_over, d0_over = e1/e2, e0/e2
        M4 = (Z-1)*(Z-re)*(Z**2+Z*d1_over+d0_over)
        H5 = Z*M4
        pmodel = Z*Ra(K.convert(a0), Z*xe)
        def J(f):
            return sum((Z**(j+1)*(c/K.convert(j+1)) for (j,), c in f.items()), S.zero)
        def det3(rows):
            u, v, w = rows
            return (u[0]*(v[1]*w[2]-v[2]*w[1])-u[1]*(v[0]*w[2]-v[2]*w[0])
                    +u[2]*(v[0]*w[1]-v[1]*w[0]))
        cols = [pmodel, Z*pmodel, J(pmodel)]
        jh = J(H5)
        rems = [f.rem(M4) for f in [*cols, jh]]
        fit = [[f.get((i,), K.zero) for f in rems] for i in (0, 1, 3)]
        A = [v[:3] for v in fit]
        den = unit(det3(A))
        vals = [det3([[v[3] if k == j else v[k] for k in range(3)]
                      for v in fit])/den for j in range(3)]
        residual = jh-sum((f*v for v, f in zip(vals, cols)), S.zero)
        lin, rem = residual.div(H5)
        assert not rem and lin.degree() == 1
        se = -lin.get((0,), K.zero)/unit(lin.get((1,), K.zero))
        a1 = K.convert(a0)
        H0 = (Z*(Z-xe)*(Z-xe*re)*(Z**2+Z*xe*d1_over+xe**2*d0_over)*(Z-xe*se)
              *(Z-a1)*((Z-a1)*(Z-1)+(one-a1)**2/K.convert(5)))
        endpoint = unit(H0(one))/K.convert(42)
        j0, j1, j2 = [J(H0*Z**j)(one)-endpoint for j in range(3)]
        unit(j1-j0)  # Historic support guard; the literal subtraction does not need it.
        unit(j0*j2-j1*j1)
        rows.append(tuple(row))
    return rows


def main():
    roots43 = decl_roots(43, [2,9,22,35,42])
    a = s.Symbol("a")
    x = s.Symbol("x")
    I = s.integrate(x*(1-x)*Ra(a, x), (x, 0, 1))
    values = [21*(5-7*t)*I.subs(a, t)-1 for t in roots43]
    assert [int(v.p)*pow(int(v.q), -1, 43) % 43 for v in values] == [12,32,10,11,39]
    trace_identities()
    data = universal_banks()
    leading_zero(roots43)
    roots181 = decl_roots(181, [52,81,91,101,130])
    regular = terminal_bank(roots181, data, half=False)
    half = terminal_bank(roots181, data, half=True)
    assert regular == [
        (52,129,65,16,156,16,80,100,147,142), (81,72,49,76,111,165,47,75,56,48),
        (91,169,170,61,177,127,105,136,133,56), (101,106,154,41,80,36,143,143,117,116),
        (130,40,73,125,118,2,84,23,36,65)]
    assert half == [
        (52,107,44,34,26,112,80,123,93,119,66,53), (81,107,60,34,20,116,69,125,115,90,174,19),
        (91,107,29,34,71,127,47,64,131,24,150,23), (101,107,165,34,51,109,45,162,50,168,112,148),
        (130,107,79,34,74,53,36,176,60,49,13,123)]
    print("regular terminal rows mod 181:", regular)
    print("half-third terminal rows mod 181:", half)


if __name__ == "__main__":
    main()
