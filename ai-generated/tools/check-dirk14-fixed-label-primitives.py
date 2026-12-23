"""Exact candidate generation for the misplaced-endpoint primitive equation."""
from itertools import combinations
from functools import reduce
import sympy as sp

X, u = sp.symbols("X u")


def primitive(f):
    F = sp.integrate(f, X)
    return F - F.subs(X, 0)


def pencil_polys(M, S):
    """Return W0,B0 in the common exact coefficient field."""
    assert M.degree() == 3 and M.LC() == 1 and M.eval(0) == S.eval(0) == 0
    assert sp.gcd(M, M.diff()).degree() == 0 and S.degree() <= 6
    # This is interpolation modulo M without explicitly computing its roots.
    W0 = (-S.diff() * sp.invert(M.diff(), M)).rem(M)
    B0 = (S.diff() + M.diff() * W0).exquo(M) + W0.diff()
    return W0, B0


def pencil(M, S):
    return tuple(f.as_expr() for f in pencil_polys(
        sp.Poly(M, X, domain=sp.QQ), sp.Poly(S, X, domain=sp.QQ)))


def maximal_minors(M, B0, W0):
    """Same coefficient pencil over QQ or a finite field."""
    def pu(f):
        return sp.Poly(f, u, domain=M.domain)
    dM = M.diff()
    B = [pu(B0.nth(i) + 2*dM.nth(i)*u) for i in range(4)]
    W = [pu(W0.nth(i) + M.nth(i)*u) for i in range(4)]
    return coefficient_minors(B,W)


def coefficient_minors(B,W):
    """Four maximal minors of [B, XB, W], in the scalar parameter ring."""
    zero = B[0]*0
    rows = [[B[i], B[i-1] if i else zero, W[i]] for i in range(4)]

    def det(a,b,c):
        return (a[0]*(b[1]*c[2]-b[2]*c[1])
                - a[1]*(b[0]*c[2]-b[2]*c[0])
                + a[2]*(b[0]*c[1]-b[1]*c[0]))
    return [det(*(rows[i] for i in inds)) for inds in combinations(range(4),3)]



def candidates(M, S):
    """All normalized primitive candidates, over real labels supplied in QQ."""
    W0, B0 = pencil(M, S)
    dM = sp.diff(M, X)
    B = sp.expand(B0 + 2*u*dM)
    W = sp.expand(W0 + u*M)
    if sp.rem(B0, dM, X) == 0:
        rem = sp.Poly(sp.rem(W, dM, X), X)
        g = sp.Poly(sp.gcd_list(rem.all_coeffs()), u)
        assert 0 <= g.degree() <= 1
    else:
        Mq, Bq, Wq = (sp.Poly(f, X, domain=sp.QQ) for f in (M, B0, W0))
        g = reduce(sp.gcd, maximal_minors(Mq, Bq, Wq))
        assert 0 <= g.degree() <= 2
    result = []
    for v in g.real_roots():
        bv = sp.simplify(B.subs(u, v))
        if bv == 0:
            continue
        wv = sp.simplify(W.subs(u, v))
        ell, rem = sp.div(wv, bv, X, extension=True)
        assert sp.expand(rem) == 0 and sp.Poly(ell, X).degree() <= 1
        F = primitive(sp.expand(M*bv))
        assert sp.simplify(F-ell*sp.diff(F, X)-S) == 0
        result.append((v, F, ell))
    return result


def check():
    M = X*(X-1)*(X-2)
    B0, W0 = -6*X, -sp.Rational(4,3)*X
    S = primitive(M*B0)-M*W0
    assert pencil(M, S) == (W0, B0)
    assert [v for v, _, _ in candidates(M, S)] == [0,1]

    # Exercise quadratic, linear, constant B and proportional B0.
    for B in (X**2+3*X+1, X+2, sp.Integer(3), sp.diff(M, X)):
        for ell in (sp.Integer(0), sp.Rational(1,3), 2*X-1):
            F = primitive(M*B)
            S = F-ell*M*B
            result = candidates(M,S)
            assert any(sp.simplify(f-F)==0 and sp.simplify(l-ell)==0 for _, f, l in result)
    # Zero B at one root is not a primitive.
    assert candidates(M, sp.Integer(0)) == []

    # Fixed-data screens of the exact Jacobi form, not valid RK tableaux.
    D6 = sp.Poly(sp.jacobi(6,1,1,2*X-1),X).monic().as_expr()
    for i in range(1,13):
        labels = [sp.Rational(j, i+11) for j in range(1,7)]
        p = (X-labels[0])*(X-labels[1])
        Q = sp.prod(X-t for t in labels[2:])
        S = p*Q-(p*Q).subs(X,0)*D6/D6.subs(X,0)
        assert candidates(X*p,S) == []
    print("Two-candidate witness, 12 planted cases, zero case and 12 fixed Jacobi-form screens passed.")


def check_endpoint_normalization():
    """Label-free forward primitive reconstruction and six-candidate cap."""
    a,kappa,z = sp.symbols("a kappa z")
    p = (X-1)*(X-a)
    M = X*p
    basis = [primitive(M*X**i) for i in range(3)]
    rows = sp.Matrix([[f.subs(X,t) for f in basis] for t in (a,1)])
    assert sp.factor(rows[:, :2].det()) == a**3*(a-1)**3/120
    D5,D6 = [sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic() for n in (5,6)]
    assert sp.gcd(D5,D6).degree() == 0
    count = 0
    for t in (sp.Rational(1,3),sp.Rational(2,3),-1,2,sp.Rational(3,5),-sp.Rational(2,3)):
        if D6.eval(t)==0:
            continue
        p0 = sp.Poly(p.subs(a,t),X,domain=sp.QQ)
        mat = rows.subs(a,t)
        for v in (1,2,-1):
            b0,b1 = mat[:,:2].inv()*(sp.Matrix([D6.eval(t),D6.eval(1)])-v*mat[:,2])
            H = sp.Poly(X*(b0+b1*X+v*X**2),X,domain=sp.QQ)
            F = sp.Poly(primitive((p0*H).as_expr()),X,domain=sp.QQ)
            U = (F-D6).exquo(p0)
            if sp.gcd(U,H).degree()!=0:
                continue
            Pa = (D5-D6.mul_ground(D5.eval(t)/D6.eval(t))).exquo(sp.Poly(X-t,X,domain=sp.QQ))
            inv = sp.invert(U,H)
            R0 = (D6*inv).rem(H)
            R1 = (-Pa*inv).rem(H)
            K = sp.QQ.poly_ring(kappa)
            R = sp.Poly(R0.as_expr()+kappa*R1.as_expr(),X,domain=K)
            V = sp.Poly(D6.as_expr()-kappa*Pa.as_expr(),X,domain=K)
            assert (U.set_domain(K)*R-V).rem(H.set_domain(K)).is_zero
            if R.degree()!=2:
                continue
            remainder = V.prem(R)
            assert not remainder.is_zero
            assert all(sp.Poly(c,kappa).degree() <= 6 for c in remainder.all_coeffs())
            W0 = (U*R0-D6).exquo(H)
            W1 = (U*R1+Pa).exquo(H)
            assert W0.degree() <= 3 and W1.degree() <= 3
            rp = [sp.Poly(R0.nth(i)+kappa*R1.nth(i),kappa,domain=sp.QQ) for i in range(4)]
            wp = [sp.Poly(W0.nth(i)+kappa*W1.nth(i),kappa,domain=sp.QQ) for i in range(4)]
            minors = coefficient_minors(rp,wp)
            assert 0 <= reduce(sp.gcd,minors).degree() <= 2
            if sp.gcd(R0,R1).degree()==0:
                cols = [R0, R0*sp.Poly(X,X), R1, R1*sp.Poly(X,X)]
                matrix = sp.Matrix(4,4,lambda i,j:cols[j].nth(i))
                assert matrix.det()!=0
                q = matrix.inv()*sp.Matrix([W0.nth(i)+kappa*W1.nth(i) for i in range(4)])
                equations = [sp.Poly(q[i+2]-kappa*q[i],kappa) for i in range(2)]
                assert all(f.degree()<=2 for f in equations)
                assert 0 <= reduce(sp.gcd,equations).degree() <= 2
            count += 1
    assert count == 18
    print("Endpoint normalization: exact rank determinant and 18 primitive pencil screens.")


def check_endpoint_curve():
    """Nonzero resultants in forward primitive parameters; constant B excluded."""
    a,kappa = sp.symbols("a kappa")
    D5q,D6q = [sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic() for n in (5,6)]
    D6a = D6q.as_expr().subs(X,a)
    E = sp.Poly(sp.cancel(((2*a-1)*D6a-a**3*(2-a)*D6q.eval(1))/(a-1)),a)
    assert E.degree()==6 and [(f.degree(),m) for f,m in sp.factor_list(E)[1]]==[(6,1)]
    prime = 1009
    K = sp.GF(prime).poly_ring(kappa)
    def pp(f):
        return sp.Poly(f,X,modulus=prime)
    def red(c):
        return int(c.p)*pow(int(c.q),-1,prime)%prime
    def J(f):
        return pp(sum(int(c)*pow(i[0]+1,-1,prime)%prime*X**(i[0]+1)
                      for i,c in f.terms()))
    D5,D6 = [pp(sum(red(c)*X**i[0] for i,c in f.terms())) for f in (D5q,D6q)]
    for A,z,degree,value in ((673,1,6,778),(673,0,5,87),(457,0,4,648)):
        p = pp((X-1)*(X-A))
        M = pp(X)*p
        F0,F1,F2 = [J(M*pp(X**i)) for i in range(3)]
        aa,bb,cc,dd = [int(v)%prime for v in
                       (F0.eval(A),F1.eval(A),F0.eval(1),F1.eval(1))]
        det = (aa*dd-bb*cc)%prime
        assert det and D6.eval(A)
        A0,A1 = int(D6.eval(A)-z*F2.eval(A)),int(D6.eval(1)-z*F2.eval(1))
        b0 = (dd*A0-bb*A1)*pow(det,-1,prime)%prime
        b1 = (aa*A1-cc*A0)*pow(det,-1,prime)%prime
        H = pp(X*(b0+b1*X+z*X**2))
        F = J(p*H)
        assert F.eval(A)==D6.eval(A) and F.eval(1)==D6.eval(1)
        U = (F-D6).exquo(p)
        assert sp.gcd(U,H).degree()==0
        Pa = (D5-D6.mul_ground(int(D5.eval(A))*pow(int(D6.eval(A))%prime,-1,prime)%prime)).exquo(pp(X-A))
        T = sp.Poly(D6.as_expr()-kappa*Pa.as_expr(),X,domain=K)
        if H.degree()==1:
            assert degree==4 and sum(red(c)*pow(A,i[0],prime) for i,c in E.terms())%prime==0
            r0 = T.nth(0)*pow(int(U.eval(0))%prime,-1,prime)
            r1 = -T.nth(5)-U.nth(3)
            R = sp.Poly(-X*X+r1*X+r0,X,domain=K)
        else:
            inv = sp.invert(U,H)
            R0,R1 = (D6*inv).rem(H),(-Pa*inv).rem(H)
            if H.degree()==2:
                assert degree==5
                R0 -= H.mul_ground(pow(b1,-1,prime))
            else:
                assert H.degree()==3 and degree==6
            R = sp.Poly(R0.as_expr()+kappa*R1.as_expr(),X,domain=K)
        remainder = T.prem(R)
        f,g = [sp.Poly(remainder.nth(i),kappa,modulus=prime) for i in (0,1)]
        assert f.degree()==g.degree()==degree and int(f.resultant(g))%prime==value
        if z:
            W0 = (U*R0-D6).exquo(H)
            W1 = (U*R1+Pa).exquo(H)
            rp = [sp.Poly(R0.nth(i)+kappa*R1.nth(i),kappa,modulus=prime) for i in range(4)]
            wp = [sp.Poly(W0.nth(i)+kappa*W1.nth(i),kappa,modulus=prime) for i in range(4)]
            ds = coefficient_minors(rp,wp)
            assert ds[0].degree()==ds[1].degree()==3
            assert int(ds[0].resultant(ds[1]))%prime==369
    print("Endpoint curve: cubic resultant 369, prior remainder checks 778, 87, 648 mod 1009.")


def check_jacobi_hull():
    """Nonvanishing modulo 1009 of every factor of the symmetric eliminant."""
    prime = 1009
    tau, kappa = 505, 219
    roots = (56,113,135,505,875,897,954)
    v, w = (-5,8,3,4), (7,7,9,9)

    def pp(f):
        return sp.Poly(f, X, modulus=prime)
    def product(labels):
        return pp(sp.prod(X-t for t in labels))
    def jacobi(n):
        d = sp.Poly(sp.jacobi(n,1,1,2*X-1), X).monic()
        return pp(sum((int(c.p)*pow(int(c.q),-1,prime)%prime)*X**k[0]
                      for k,c in d.terms()))

    D5,D6 = jacobi(5),jacobi(6)
    T = pp(X-tau)*D6-D5.mul_ground(kappa)
    assert 2*tau % prime == 1 and T == product(roots)
    assert len(set((0,1)+roots)) == 9
    assert all(D6.eval(t) != 0 for t in (0,1)+roots)
    assert sp.gcd(T,T.diff()).degree() == 0
    # A wrong-origin complete pair either includes 1 (105 choices)
    # or leaves 1 at the center (another 105). Neither endpoint is split.
    partitions = [( (1,a), Q) for a in roots
                  for Q in combinations([z for z in roots if z!=a],4)]
    partitions += [(p,Q) for p in combinations(roots,2)
                   for Q in combinations([z for z in roots if z not in p],4)]
    assert len(partitions) == 210
    for left,split in partitions:
        p,Q = product(left),product(split)
        M = pp(X)*p
        S = p*Q-D6.mul_ground(int((p*Q).eval(0))*pow(int(D6.eval(0))%prime,-1,prime)%prime)
        W0,B0 = pencil_polys(M,S)
        minors = maximal_minors(M,B0,W0)
        def combo(coeffs):
            return sum((f.mul_ground(c) for f,c in zip(minors,coeffs)),
                       sp.Poly(0,u,modulus=prime))
        f,g = combo(v),combo(w)
        assert f.degree() == g.degree() == 3
        assert sp.gcd(f,g).degree() == 0 and sp.resultant(f,g) != 0
    print("210 Jacobi-hull resultant factors nonzero modulo 1009.")


def check_symmetric_split():
    """One-variable exclusion for every reflection-invariant split hull."""
    a = sp.Symbol("a")
    K = sp.QQ.frac_field(a)

    def pp(f):
        return sp.Poly(f, X, domain=K)
    D5,D6 = [pp(sp.Poly(sp.jacobi(n,1,1,2*X-1), X).monic().as_expr())
             for n in (5,6)]
    kappa = sp.cancel((a-sp.Rational(1,2))*D6.as_expr().subs(X,a)
                      /D5.as_expr().subs(X,a))
    T = pp(X-sp.Rational(1,2))*D6-D5.mul_ground(kappa)
    Q = T.exquo(pp((X-a)*(X-1+a)*(X-sp.Rational(1,2))))
    # The exclusions a=0,1,1/2, D5(a)=0 and Q(0)=0 are geometric.
    guard = sp.Poly(a*(a-1)*(2*a-1)
                    *sp.numer(sp.cancel(D5.as_expr().subs(X,a)))
                    *sp.numer(sp.cancel(Q.eval(0))), a, domain=sp.QQ)
    def saturate(f):
        f = sp.Poly(f, a, domain=sp.QQ)
        assert not f.is_zero
        while (d := sp.gcd(f,guard)).degree() > 0:
            f = f.exquo(d)
        return f.monic()

    def necessary_factor(p):
        p = pp(p)
        M = pp(X)*p
        S = p*Q-D6.mul_ground((p*Q).eval(0)/D6.eval(0))
        W0,B0 = pencil_polys(M,S)
        # Clear all rational-function denominators; no permitted zero is lost.
        den = sp.lcm_list([sp.denom(c) for z in (W0,B0) for c in z.all_coeffs()])
        assert saturate(den).degree() == 0
        def clear(f):
            return sp.Poly(sp.cancel(f.as_expr()*den),X,domain=sp.QQ.poly_ring(a))
        minors = maximal_minors(*map(clear,(M,B0,W0)))
        ps = []
        for d in minors:
            content,prim = d.primitive()
            assert saturate(content).degree() == 0 and prim.degree() == 3
            ps.append(prim.set_domain(K))
        resultants = [sp.Poly(sp.numer(sp.cancel(sp.resultant(f,g,u))),a,domain=sp.QQ)
                      for f,g in combinations(ps,2)]
        remaining = saturate(reduce(sp.gcd,resultants))
        return remaining,den,M

    half = sp.Rational(1,2)
    remaining,den,M = necessary_factor((X-1)*(X-a))
    R_half,_,_ = necessary_factor((X-1)*(X-half))
    R_pair,_,_ = necessary_factor((X-a)*(X-1+a))
    R_both_proper,_,_ = necessary_factor((X-a)*(X-half))
    assert [f.degree() for f in (remaining,R_half,R_pair,R_both_proper)] == [48,12,76,42]
    # Nonreflected center at a (crossed endpoints), or center 1 with
    # the opposite pair containing 1/2 or 1-a, respectively.
    for f,g in ((remaining,R_half),(R_half,R_pair),(remaining,R_both_proper)):
        assert sp.gcd(f,g).degree() == 0
    print("All three other symmetric-split layouts have coprime joint factors.")
    assert remaining.degree() == 48
    # Exact factorization over QQ: the residual factor is irreducible.
    assert [(f.degree(),m) for f,m in sp.factor_list(remaining)[1]] == [(48,1)]

    # A single good specialization in the number field proves a nonzero
    # cofactor, and then a nonzero necessary split-product minor.
    prime, A = 1009, 912
    def red(c):
        c = sp.Rational(c)
        return int(c.p)*pow(int(c.q),-1,prime)%prime
    def specP(f):
        return sp.Poly(sum(red(sp.cancel(c.subs(a,A)))*X**k[0]
                           for k,c in f.terms()),X,modulus=prime)
    assert sum(red(c)*pow(A,k[0],prime) for k,c in remaining.terms())%prime == 0
    assert red(den.subs(a,A)) != 0 and red(guard.eval(A)) != 0
    M0,Q0,D60 = map(specP,(M,Q,D6))
    assert sp.gcd(M0,M0.diff()).degree() == 0
    p0 = M0.exquo(sp.Poly(X,X,modulus=prime))
    S0 = p0*Q0-D60.mul_ground(int((p0*Q0).eval(0))
                              *pow(int(D60.eval(0))%prime,-1,prime)%prime)
    W00,B00 = pencil_polys(M0,S0)
    ds = maximal_minors(M0,B00,W00)
    f,g = ds[:2]
    assert f.degree() == g.degree() == 3
    common = sp.gcd(f,g)
    assert common.degree() == 1
    U = (-int(common.nth(0))*pow(int(common.nth(1))%prime,-1,prime))%prime
    assert U == 410 and all(d.eval(U) == 0 for d in ds)
    # Five rows determine the five positive powers in the evaluation vector.
    rows = [[int((j*sp.Poly(u**k,u,modulus=prime)).nth(i))%prime
             for i in range(6)] for j in (f,g) for k in range(3)]
    assert any(int(sp.Matrix([r[1:] for r in selected]).det())%prime != 0
               for selected in combinations(rows,5))

    H = -sp.Poly(X,X,modulus=prime)*(B00+M0.diff().mul_ground(2*U))
    reflected = sp.Poly(H.as_expr().subs(X,1-X),X,modulus=prime)
    r1,r2 = (H*reflected).rem(Q0),D60.rem(Q0)
    assert (int(r1.nth(0))*int(r2.nth(1))-int(r1.nth(1))*int(r2.nth(0)))%prime == 706
    print("Mirrored wrong-endpoints: residual irreducible degree 48; split-product minor 706 mod 1009.")


def check_asymmetric_center():
    """All remaining asymmetric splits in a symmetric nine-clock hull."""
    # FLINT makes the exact multivariate resultants compact and fast.
    from flint import fmpq_mpoly_ctx, fmpq
    a,b = sp.symbols("a b")
    K = sp.QQ.frac_field(a,b)
    def pp(f):
        return sp.Poly(f,X,domain=K)
    D5,D6 = [pp(sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic().as_expr())
             for n in (5,6)]
    half = sp.Rational(1,2)
    kappa = sp.cancel((a-half)*D6.as_expr().subs(X,a)/D5.as_expr().subs(X,a))
    T = pp(X-half)*D6-D5.mul_ground(kappa)
    D = T.exquo(pp((X-a)*(X-1+a)*(X-half)))
    Q_half_nonsplit = (pp(X-1+a)*D).quo(pp(X-b))
    Q_pair_nonsplit = (pp(X-half)*D).quo(pp(X-b))  # exact at every root b of D
    ctx = fmpq_mpoly_ctx.get(["a","b","u"])
    def convert(f):
        return ctx.from_dict({k:fmpq(int(c.p),int(c.q))
                              for k,c in sp.Poly(f,a,b,u).terms()})
    base_guard = (a*(a-1)*(2*a-1)
                  *sp.numer(sp.cancel(D5.as_expr().subs(X,a)))
                  *sp.numer(sp.cancel(D.eval(0))))
    def certify(Q,p,degree,prime,A,B,opposites,relation=None,split_quadratic=None):
        # b denotes a literal abscissa in the first cases, but a sum in
        # the final case. Do not exclude a zero or unit sum.
        guard = convert(base_guard*(b*(b-1) if relation is None else 1))
        def saturate(f):
            assert not f.is_zero()
            while not (d := f.gcd(guard)).is_constant():
                f = f/d
            return f
        p = pp(p)
        M = pp(X)*p
        S = p*Q-D6.mul_ground((p*Q).eval(0)/D6.eval(0))
        W0,B0 = pencil_polys(M,S)

        den = sp.lcm_list([sp.denom(c) for z in (W0,B0) for c in z.all_coeffs()])
        assert saturate(convert(den)).is_constant()
        def clear(f):
            return sp.Poly(sp.cancel(f.as_expr()*den),X,domain=sp.QQ.poly_ring(a,b))
        fs = []
        for d in maximal_minors(*map(clear,(M,B0,W0))):
            content,prim = d.primitive()
            assert saturate(convert(content)).is_constant() and prim.degree() == 3
            fs.append(convert(prim.as_expr()))
        Dnum = sp.numer(sp.cancel(D.as_expr().subs(X,b) if relation is None else relation))
        Dfl = convert(Dnum)
        us = [f.resultant(g,"u") for f,g in combinations(fs,2)]
        norms = [r.resultant(Dfl,"b") for r in us]
        residual = saturate(reduce(lambda f,g:f.gcd(g),norms))
        factors = residual.factor()[1]
        assert len(factors)==1 and factors[0][1]==1 and factors[0][0].degrees()==(degree,0,0)
        P = factors[0][0]

        def red(c):
            return int(c.numerator)*pow(int(c.denominator),-1,prime)%prime
        def aev(f):
            coeff = {}
            for (i,j,k),c in f.to_dict().items():
                assert k==0
                coeff[j]=(coeff.get(j,0)+red(c)*pow(A,i,prime))%prime
            return sp.Poly(sum(v*b**i for i,v in coeff.items()),b,modulus=prime)
        assert aev(P).is_zero and aev(guard).eval(B) != 0
        Dmod = aev(Dfl)
        assert Dmod.degree()==4 and Dmod.eval(B)==0
        rs = [aev(r).rem(Dmod) for r in us]
        assert all(r.eval(B)==0 for r in rs)
        rows = [[int((r*sp.Poly(b**k,b,modulus=prime)).rem(Dmod).nth(i))%prime
                 for i in range(4)] for r in rs for k in range(4)]
        assert any(int(sp.Matrix([r[1:] for r in sel]).det())%prime
                   for sel in combinations(rows,3))

        def specP(f):
            return sp.Poly(sum(red(sp.cancel(c.subs({a:A,b:B})))*X**k[0]
                               for k,c in f.terms()),X,modulus=prime)
        if split_quadratic is not None:
            ee,roots = split_quadratic
            z = sp.Symbol("z")
            quad = sp.Poly(z*z-B*z+red(sp.cancel(ee.subs({a:A,b:B}))),z,modulus=prime)
            assert len(set(roots)) == 2 and all(r not in (0,1) for r in roots)
            assert quad == sp.Poly(sp.prod(z-r for r in roots),z,modulus=prime)
        Qmod,D6mod = map(specP,(Q,D6))
        Qref = sp.Poly(Qmod.as_expr().subs(X,1-X),X,modulus=prime)
        for opposite,value in opposites:
            p2 = sp.Poly(opposite,X,modulus=prime)
            M2 = sp.Poly(X,X,modulus=prime)*p2
            S2 = p2*Qref-D6mod.mul_ground(int((p2*Qref).eval(0))
                                         *pow(int(D6mod.eval(0))%prime,-1,prime)%prime)
            w2,b2 = pencil_polys(M2,S2)
            f,g = maximal_minors(M2,b2,w2)[:2]
            assert f.degree()==g.degree()==3 and int(f.resultant(g))%prime==value
        print(f"Degree-{degree} factor, opposite resultants {[v for _,v in opposites]} mod {prime}.")

    # The forward root a is the proper nonsplit root paired with 1.
    # After reflection the other complete pair can use 1-b, half,
    # or both of those proper roots.
    certify(Q_half_nonsplit,(X-1)*(X-a),180,1009,891,901,[
        ((X-1)*(X-(1-901)),460),
        ((X-1)*(X-505),541),
        ((X-505)*(X-(1-901)),50),
    ])
    # If 1 is paired with the half, the opposite complete pair
    # consists of the other two proper nonsplit roots.
    certify(Q_half_nonsplit,(X-1)*(X-half),48,1013,20,352,[
        ((X-(1-20))*(X-(1-352)),205),
    ])

    # Midpoint split, nonsplit triple {a,1-a,b}.
    certify(Q_pair_nonsplit,(X-1)*(X-a),180,1009,25,497,[
        ((X-1)*(X-25),761),
        ((X-1)*(X-(1-497)),408),
        ((X-25)*(X-(1-497)),929),
    ])
    certify(Q_pair_nonsplit,(X-1)*(X-b),168,1009,228,124,[
        ((X-228)*(X-(1-228)),959),
    ])

    # The three nonsplit proper labels lie in different reflected pairs.
    # Here b is the sum of the two labels other than a, not a clock.
    e = sp.cancel((D.nth(2)-1-b+b*b)/2)
    relation = sp.cancel(e*(1-b+e)-D.eval(0))
    Q_distinct = pp((X-half)*(X-1+a)*(X*X-(2-b)*X+1-b+e))
    certify(Q_distinct,(X-1)*(X-a),168,1019,728,945,[
        ((X-(1-976))*(X-(1-988)),16),
        ((X-1)*(X-(1-976)),972),
        ((X-1)*(X-(1-988)),895),
    ],relation=relation,split_quadratic=(e,(976,988)))


def check_affine_b_census():
    """Exclude all affine nonconstant B via six exact univariate factors."""
    from flint import fmpq_mpoly_ctx,fmpq
    a,kappa = sp.symbols("a kappa")
    K = sp.QQ.frac_field(a)
    def pp(f):
        return sp.Poly(f,X,domain=K)
    D5,D6 = [pp(sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic().as_expr())
             for n in (5,6)]
    p = pp((X-1)*(X-a))
    M = pp(X)*p
    basis = [pp(primitive((M*pp(X**i)).as_expr())) for i in range(2)]
    rows = sp.Matrix([[f.eval(t) for f in basis] for t in (a,1)])
    b0,b1 = map(sp.cancel,rows.inv()*sp.Matrix([D6.eval(a),D6.eval(1)]))
    H = pp(X*(b0+b1*X))
    F = pp(primitive((p*H).as_expr()))
    U = (F-D6).exquo(p)
    Pa = (D5-D6.mul_ground(D5.eval(a)/D6.eval(a))).exquo(pp(X-a))
    inv = sp.invert(U,H)
    R0,R1 = (D6*inv).rem(H)-H.mul_ground(1/b1),(-Pa*inv).rem(H)
    rd = sp.lcm_list([sp.denom(c) for f in (R0,R1) for c in f.all_coeffs()])
    vd = sp.lcm_list([sp.denom(c) for f in (D6,Pa) for c in f.all_coeffs()])
    ctx = fmpq_mpoly_ctx.get(["X","a","kappa"])
    x,_,_ = ctx.gens()
    def cv(f):
        return ctx.from_dict({i:fmpq(int(v.p),int(v.q))
                              for i,v in sp.Poly(sp.cancel(f),X,a,kappa).terms()})
    def coeff(f,i):
        return ctx.from_dict({(0,j,l):c for (h,j,l),c in f.to_dict().items() if h==i})
    guard = cv(a*(a-1)*D6.eval(a)*sp.numer(b1)*sp.numer(sp.cancel(U.resultant(H))))
    def sat(f):
        assert not f.is_zero()
        while not (d:=f.gcd(guard)).is_constant():
            f = f/d
        return f
    assert sat(cv(rd*vd)).is_constant()
    R = sat(cv((R0.as_expr()+kappa*R1.as_expr())*rd))
    V = cv((D6.as_expr()-kappa*Pa.as_expr())*vd)
    lc = coeff(R,2)
    assert sat(lc).is_constant()
    for i in range(6,1,-1):
        V = sat(lc*V-coeff(V,i)*x**(i-2)*R)
    p0,p1 = [sat(coeff(V,i)) for i in (0,1)]
    result = sat(p0.resultant(p1,"kappa"))
    factors = {(f.degrees()[1],m):f for f,m in result.factor()[1]}
    expected = {
        (35,1):(1009,197,(5,5),346,(61,501)),
        (140,1):(1009,873,(5,5),458,(468,704)),
        (145,1):(1019,828,(5,5),852,(1013,0)),
        (210,1):(1009,735,(5,5),152,(695,274,486)),
        (30,4):(1009,592,(4,4),None,729),
        (35,6):(1021,56,(3,3),None,953),
    }
    assert set(factors)==set(expected) and sum(d*m for d,m in factors)==860

    for key,(prime,A,degs,kap,witness) in expected.items():
        factor = factors[key]
        # Degrees in the characteristic-zero number field, not merely
        # degrees after specialization. Leading drops are retained.
        def kdegree(f):
            good = []
            for i in range(f.degrees()[2]+1):
                c = ctx.from_dict({(0,j,0):v for (_,j,l),v in f.to_dict().items() if l==i})
                if not divmod(c,factor)[1].is_zero():
                    good.append(i)
            return max(good,default=-1)
        assert (kdegree(p0),kdegree(p1)) == degs
        def red(c):
            return int(c.numerator)*pow(int(c.denominator),-1,prime)%prime
        def at(f):
            return sum(red(v)*pow(A,j,prime) for (_,j,_),v in f.to_dict().items())%prime
        assert at(factor)==0 and at(guard)!=0
        def spec(f):
            return sp.Poly(sum(red(c.subs(a,A))*X**i[0] for i,c in f.terms()),
                           X,modulus=prime)
        H0,U0,D60,Pa0,r0,r1 = map(spec,(H,U,D6,Pa,R0,R1))
        assert H0.degree()==2 and sp.gcd(U0,H0).degree()==0
        KK = sp.GF(prime).poly_ring(kappa)
        T = sp.Poly(D60.as_expr()-kappa*Pa0.as_expr(),X,domain=KK)
        R = sp.Poly(r0.as_expr()+kappa*r1.as_expr(),X,domain=KK)
        prem = T.prem(R)
        f,g = [sp.Poly(prem.nth(i),kappa,modulus=prime) for i in (0,1)]
        assert (f.degree(),g.degree())==degs
        if kap is None:
            assert int(f.resultant(g))%prime==witness
            continue
        common = sp.gcd(f,g)
        assert common.degree()==1 and common.eval(kap)==0
        # Degree-one gcd of two quintics implies the Sylvester matrix
        # has rank nine. Verify the positive-power columns explicitly.
        rows = [[int((q*sp.Poly(kappa**j,kappa,modulus=prime)).nth(i))%prime
                 for i in range(10)] for q in (f,g) for j in range(5)]
        assert any(int(sp.Matrix([r[1:] for r in selected]).det())%prime
                   for selected in combinations(rows,9))
        T0,R0m = [sp.Poly(f.as_expr().subs(kappa,kap),X,modulus=prime) for f in (T,R)]
        Q0 = T0.exquo(R0m)
        _,rr = (U0-Q0).div(H0)
        if key!=(210,1):
            assert tuple(int(rr.nth(i))%prime for i in (1,0))==witness
            continue
        assert rr.is_zero
        b,c = 506,750
        assert R0m == -sp.Poly((X-b)*(X-c),X,modulus=prime)
        Qref = sp.Poly((-Q0.as_expr()).subs(X,1-X),X,modulus=prime)
        for p2e,value in zip(((X-1)*(X-1+b),(X-1)*(X-1+c),
                              (X-1+b)*(X-1+c)),witness):
            p2 = sp.Poly(p2e,X,modulus=prime)
            M2 = sp.Poly(X,X,modulus=prime)*p2
            S2 = p2*Qref-D60.mul_ground(int((p2*Qref).eval(0))
                                       *pow(int(D60.eval(0))%prime,-1,prime)%prime)
            w2,b2 = pencil_polys(M2,S2)
            f2,g2 = maximal_minors(M2,b2,w2)[:2]
            assert f2.degree()==g2.degree()==3 and int(f2.resultant(g2))%prime==value
    print("Affine B: all six irreducible resultant factors excluded.")


def check_quadratic_b_curve():
    """Exclude both quadratic forward pencils using the opposite endpoint."""
    import sympy as s
    from flint import fmpq_mpoly_ctx,fmpq
    X,a,z,k=s.symbols('X a z k')
    K=s.QQ.frac_field(a,z)
    def pp(f):return s.Poly(f,X,domain=K)
    D5,D6=[pp(s.Poly(s.jacobi(n,1,1,2*X-1),X).monic().as_expr()) for n in (5,6)]
    p=pp((X-1)*(X-a));M=pp(X)*p
    def J(f):
        return pp(sum(c*X**(i[0]+1)/(i[0]+1) for i,c in f.terms()))
    Fs=[J(M*pp(X**i)) for i in range(3)]
    m=s.Matrix([[f.eval(v) for f in Fs] for v in (a,1)])
    b0,b1=m[:,:2].inv()*(s.Matrix([D6.eval(a),D6.eval(1)])-z*m[:,2])
    B=pp(s.cancel(b0)+s.cancel(b1)*X+z*X**2)
    H=pp(X)*B
    F=J(p*H)
    U=(F-D6).exquo(p)
    Pa=(D5-D6.mul_ground(D5.eval(a)/D6.eval(a))).exquo(pp(X-a))

    den=s.lcm_list([s.denom(c) for f in (B,U) for c in f.all_coeffs()])
    vden=s.lcm_list([s.denom(c) for f in (D6,Pa) for c in f.all_coeffs()])

    ctx=fmpq_mpoly_ctx.get(['X','a','z','k'])
    x,A,Z,Kk=ctx.gens()
    def cv(f):
        return ctx.from_dict({i:fmpq(int(v.p),int(v.q)) for i,v in s.Poly(s.cancel(f),X,a,z,k).terms()})
    bs=cv(B.as_expr()*den); us=cv(U.as_expr()*den)
    vs=cv((D6.as_expr()-k*Pa.as_expr())*vden)
    def coeff(f,i):
        return ctx.from_dict({(0,j,l,m):c for (h,j,l,m),c in f.to_dict().items() if h==i})
    u0,v0=coeff(us,0),coeff(vs,0)
    J0=(u0*vs-v0*us)/x
    L=coeff(bs,2)
    def prem(f,divisor,start,end):
        lc=coeff(divisor,end)
        for i in range(start,end-1,-1):
            f=lc*f-coeff(f,i)*x**(i-end)*divisor
        return f
    u1,u2,v1=[prem(f,bs,5,2) for f in (us,x*us,J0)]
    d=coeff(u1,0)*coeff(u2,1)-coeff(u1,1)*coeff(u2,0)
    r1=coeff(v1,0)*coeff(u2,1)-coeff(v1,1)*coeff(u2,0)
    r2=coeff(u1,0)*coeff(v1,1)-coeff(u1,1)*coeff(v1,0)
    R=d*v0+r1*x+r2*x*x
    guard=cv(den*vden)*u0*L*d
    def sat(f,guard):
        assert not f.is_zero()
        while not (g:=f.gcd(guard)).is_constant():
            f=f/g
        return f
    W=(us*R-d*u0*vs)/(x*bs)
    # remove common scaling factors only; preserve rank.
    G=R.gcd(W).gcd(guard)
    R,W=R/G,W/G



    def ck(f,i):
        return ctx.from_dict({(h,j,l,0):c for (h,j,l,m),c in f.to_dict().items() if m==i})
    def det4(M):
        # Laplace using 2x2 minors
        ans=ctx.constant(0)
        from itertools import combinations
        for i,j in combinations(range(4),2):
            u,v=[h for h in range(4) if h not in (i,j)]
            ans+=(-1)**(i+j+1)*(M[0][i]*M[1][j]-M[0][j]*M[1][i])*(M[2][u]*M[3][v]-M[2][v]*M[3][u])
        return ans
    r0,r1=ck(R,0),ck(R,1)
    mat=[[coeff(f,i) for f in (r0,x*r0,r1,x*r1)] for i in range(4)]

    D=det4(mat)
    dd=[]
    for j in range(4):
        N=[row[:] for row in mat]
        for i in range(4):
            N[i][j]=coeff(W,i)
        dd.append(det4(N))
    f,g=[sat(dd[i+2]-Kk*dd[i],guard*D) for i in range(2)]
    res=sat(f.resultant(g,'k'),guard*D)
    factors=res.factor()[1]
    assert len(factors)==1 and factors[0][1]==1
    P=factors[0][0]
    assert P.degrees()==(0,210,30,0)
    common_factors=sat(D,guard).factor()[1]
    assert len(common_factors)==1 and common_factors[0][1]==1
    Pc=common_factors[0][0]
    assert Pc.degrees()==(0,65,10,0)
    prime,aa,zz,kap=101,0,0,0
    def red(c):
        return int(c.numerator)*pow(int(c.denominator),-1,prime)%prime
    def at(f):
        return sum(red(c)*pow(aa,j,prime)*pow(zz,l,prime)*pow(kap,m,prime)
                   for (_,j,l,m),c in f.to_dict().items())%prime
    def spec_k(f):
        return s.Poly(sum(red(c)*pow(aa,j,prime)*pow(zz,l,prime)*k**m
                          for (_,j,l,m),c in f.to_dict().items()),k,modulus=prime)
    def spec_x(f):
        return s.Poly(sum(red(c)*pow(aa,j,prime)*pow(zz,l,prime)*pow(kap,m,prime)*X**h
                          for (h,j,l,m),c in f.to_dict().items()),X,modulus=prime)
    # The opposite primitive must vanish at the misplaced endpoint 1.
    # Recover it modulo Q from the same forward linear solve; this gives
    # a much smaller obstruction than a second primitive resultant.
    r0,r1,w0,w1=ck(R,0),ck(R,1),ck(W,0),ck(W,1)
    def ev1(f):
        return sum(coeff(f,i) for i in range(f.degrees()[0]+1))
    E=sat(ev1(r0)*ev1(w1)-ev1(r1)*ev1(w0),guard)
    assert E.degrees()==(0,30,5,0)
    ef=E.factor()[1]
    assert len(ef)==1 and ef[0][1]==1
    cp=E.resultant(Pc,'z')
    p0=E.resultant(P,'z')
    assert cp.degrees()==(0,584,0,0) and p0.degrees()==(0,1830,0,0)
    common_projection=cp.factor()[1]
    coprime_projection=p0.factor()[1]
    def project_factors(fs,expected):
        forbidden=cv(a*(a-1)*D6.eval(a))
        found={}
        for ff,mult in fs:
            deg=ff.degrees()[1]
            if deg<=6:
                assert (forbidden%ff).is_zero()
            else:
                assert mult==1
                found[deg]=ff
        assert set(found)==set(expected)
        return found
    pcfs=project_factors(common_projection,(60,120,160))
    pfs=project_factors(coprime_projection,(240,960))
    def spec_z(f):
        return s.Poly(sum(red(c)*pow(aa,j,prime)*z**l
                          for (_,j,l,_),c in f.to_dict().items()),z,modulus=prime)
    # One number-field lemma suffices for every factor: full degrees and
    # a degree-one modular gcd bound the characteristic-zero gcd by one.
    # A vanished exact resultant then gives a unique root in that field,
    # with the indicated reduction (positive-power Sylvester rank).
    def unique_z(Pf,curve,degree):
        assert at(Pf)==0 and any(red(c)!=0 for c in Pf.to_dict().values())
        cm,em=spec_z(curve),spec_z(E)
        assert cm.degree()==degree and em.degree()==5
        zm=s.gcd(cm,em)
        assert zm.degree()==1 and zm.eval(zz)==0

    # Degree 60 is entirely a singular reconstruction. Avoid enormous
    # number-field rational expressions by a second exact resultant.
    prime,aa,zz,kap=1009,815,206,0
    unique_z(pcfs[60],Pc,10)
    d0=sat(d,cv(den*vden)*u0*L)
    assert d0.degrees()==(0,30,6,0)
    assert (E.resultant(d0,'z')%pcfs[60]).is_zero()
    em,pm,dm=map(spec_z,(E,Pc,d0))
    assert dm.degree()==6
    assert s.gcd(em,pm*dm).degree()==1
    # Both gcds in the number field are nonconstant, so they share their
    # unique root: d0=0 and consequently the forbidden determinant d=0.

    for degree,prime,aa,zz,root,kap,rem in (
            (120,1031,529,26,1,135,(430,601)),
            (160,1009,673,885,117,99,(869,236))):
        unique_z(pcfs[degree],Pc,10)
        assert at(guard)!=0
        r0m,r1m,w0m,w1m=map(spec_x,(r0,r1,w0,w1))
        assert r0m.degree()==r1m.degree()==2
        rm=s.gcd(r0m,r1m)
        assert rm.degree()==1 and rm.eval(root)==0
        assert w1m.eval(root)!=0
        assert (w0m+kap*w1m).eval(root)==0
        r,w=spec_x(R),spec_x(W)
        assert r.degree()==2
        rr=w.rem(r)
        assert tuple(int(rr.nth(i))%prime for i in (1,0))==rem

    for degree,prime,aa,zz,kap in ((240,1009,1003,632,590),
                                   (960,1013,623,801,502)):
        unique_z(pfs[degree],P,30)
        assert at(guard*D)!=0
        f0,g0=spec_k(f),spec_k(g)
        assert f0.degree()==g0.degree()==2
        kg=s.gcd(f0,g0)
        assert kg.degree()==1 and kg.eval(kap)==0
        r,w=spec_x(R),spec_x(W)
        assert r.degree()==2
        ell=w.exquo(r)
        if degree==240:
            # A collision at 1 alone is not a modular nonvanishing
            # certificate; the exact endpoint identity provides one.
            residual=spec_x(r0).eval(1)*ell.eval(1)-spec_x(w0).eval(1)
            assert int(residual)%prime==816
            continue
        b,c=846,38
        assert r.monic()==s.Poly((X-b)*(X-c),X,modulus=prime)
        Q=(spec_x(us)-ell*spec_x(x*bs)).monic()
        assert Q.degree()==4 and all(Q.eval(t)!=0 for t in (0,1,aa,b,c))
        Qref=Q.compose(s.Poly(1-X,X,modulus=prime))
        D60=s.Poly(sum(red(t)*X**i[0] for i,t in D6.terms()),X,modulus=prime)
        for p2e,value in zip(((X-1)*(X-1+b),(X-1)*(X-1+c),
                              (X-1+b)*(X-1+c)),(532,885,690)):
            p2=s.Poly(p2e,X,modulus=prime)
            M2=s.Poly(X,X,modulus=prime)*p2
            S2=p2*Qref-D60.mul_ground(int((p2*Qref).eval(0))
                                       *pow(int(D60.eval(0))%prime,-1,prime)%prime)
            w2,b2=pencil_polys(M2,S2)
            f2,g2=maximal_minors(M2,b2,w2)[:2]
            assert f2.degree()==g2.degree()==3 and int(f2.resultant(g2))%prime==value
    print("Opposite endpoint obstruction: all five non-forbidden projection factors excluded.")



def check_two_split_single_complete():
    """Exclude one correctly placed complete endpoint in the two-split chart."""
    s=sp.symbols("s")
    K=sp.QQ.frac_field(s)
    def pp(v):return sp.Poly(v,X,domain=K)
    D5,D6=[pp(sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic().as_expr())
           for n in (5,6)]
    p=pp(X**3-sp.Rational(3,2)*(1+s)*X**2+3*s*X)
    M=p.exquo(pp(X))*pp(X-s)
    cols=[f.rem(M) for f in (D6,D5,pp(X)*D6)]
    mat=sp.Matrix([[c.nth(i) for c in cols] for i in range(3)])
    det=sp.factor(mat.det())
    num=sp.Poly(sp.fraction(det)[0],s)
    factors=num.factor_list()[1]
    assert len(factors)==1 and factors[0][0].degree()==10 and factors[0][1]==1
    P=factors[0][0]
    prime,S=1279,512
    def red(v):
        v=sp.Rational(v)
        return int(v.p)*pow(int(v.q),-1,prime)%prime
    assert red(P.eval(S))==0 and any(red(c)!=0 for c in P.all_coeffs())
    assert red(mat[:2,:2].det().subs(s,S))!=0
    def spec(f):
        return sp.Poly(sum(red(c.subs(s,S))*X**i[0] for i,c in f.terms()),
                       X,modulus=prime)
    d5,d6,mm=map(spec,(D5,D6,M))
    x=sp.Poly(X,X,modulus=prime)
    T=(x-1264)*d6-938*d5
    V=T.exquo(mm)
    roots=(1255,1219,372,337)
    assert V==sp.Poly(sp.prod(X-r for r in roots),X,modulus=prime)
    for xi,value in zip(roots,(143,805,202,873)):
        q=V.exquo(x-xi)
        H=q*(x-1)*(x-S)
        # Integrate over the finite field explicitly, with degrees <= 6.
        I=sp.Poly(sum(int(c)*pow(i[0]+1,-1,prime)*X**(i[0]+1)
                      for i,c in H.terms()),X,modulus=prime)
        K=I.mul_ground(-1)+I.eval(1)
        kr,dr=K.rem(q),d6.rem(q)
        assert int(kr.nth(0)*dr.nth(1)-kr.nth(1)*dr.nth(0))%prime==value
    print("Two splits, one complete endpoint: degree-ten hull factor excluded.")


def quotient_coordinates(equations, variables, generator):
    """Exact multiplication matrix and coordinates in a cyclic generator."""
    from flint import fmpq,fmpq_mat,fmpq_poly
    gb=sp.groebner(equations,*variables,domain=sp.QQ,order="grevlex")
    assert gb.is_zero_dimensional
    leading=[g.LM(order=gb.order).exponents for g in gb.polys]
    basis=[(0,)*len(variables)]
    seen=set(basis)
    for mon in basis:
        for i in range(len(variables)):
            m=tuple(v+int(j==i) for j,v in enumerate(mon))
            if m not in seen and not any(all(x>=y for x,y in zip(m,lm))
                                         for lm in leading):
                basis.append(m)
                seen.add(m)
    n=len(basis)
    def vec(expr):
        _,r=gb.reduce(expr)
        coefficients=sp.Poly(r,*variables).as_dict()
        return [fmpq(int(coefficients[m].p),int(coefficients[m].q))
                if m in coefficients else fmpq(0) for m in basis]
    def monomial(m):
        return sp.prod(x**e for x,e in zip(variables,m))
    def matrix(columns):
        return fmpq_mat(list(map(list,zip(*columns))))
    multiplication=matrix([vec(generator*monomial(m)) for m in basis])
    characteristic=multiplication.charpoly()
    v=fmpq_mat([[int(i==0)] for i in range(n)])
    columns=[]
    for _ in range(n):
        columns.append([v[j,0] for j in range(n)])
        v=multiplication*v
    # Solving in the cyclic power basis is exact; invertibility is checked
    # by the solve itself, not inferred from a modular shape lemma.
    cyclic=matrix(columns)
    coordinates=cyclic.solve(matrix([vec(x) for x in variables
                                      if x!=generator]))
    return characteristic,[fmpq_poly([coordinates[i,j] for i in range(n)])
                           for j in range(coordinates.ncols())]


def check_two_split_both_endpoints():
    """Both endpoints split: quartic opposite hulls in two number fields."""
    from flint import fmpq,fmpq_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
    a,b,c=sp.symbols("a b c")
    K=sp.QQ.frac_field(a,b,c)
    def pp(v):return sp.Poly(v,X,domain=K)
    p=pp(X**3+a*X**2+b*X+c)
    D5,D6=[pp(sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic().as_expr())
           for n in (5,6)]
    G=p*pp(X*(X-1))
    F=pp(primitive(G.as_expr()))
    fr,dr=F.rem(p),D6.rem(p)
    minors=[fr.nth(i)*dr.nth(j)-fr.nth(j)*dr.nth(i)
            for i,j in ((0,1),(0,2),(1,2))]
    cols=[f.rem(p) for f in (D6,D5,pp(X)*D6)]
    det=sp.Matrix([[f.nth(i) for f in cols] for i in range(3)]).det()
    equations=[sp.fraction(sp.cancel(t))[0] for t in minors+[det]]
    characteristic,(af,bf)=quotient_coordinates(equations,(a,b,c),c)
    assert characteristic.degree()==75
    factors={f.degree():(f,m) for f,m in characteristic.factor()[1]}
    assert {i:m for i,(f,m) in factors.items()}=={3:1,8:2,12:2,32:1}
    def fq_rat(v):
        v=sp.Rational(v)
        return fmpq(int(v.p),int(v.q))
    # The two repeated characteristic factors force all three p-roots to
    # be Jacobi roots, which is forbidden by the nine-clock census.
    for degree in (8,12):
        f,_=factors[degree]
        q=[fmpq_poly([0,1]),bf%f,af%f,fmpq_poly([1])]
        v=[fmpq_poly([fq_rat(D6.nth(i))]) for i in range(7)]
        for i in range(6,2,-1):
            for j in range(3):
                v[i-3+j]=(v[i-3+j]-v[i]*q[j])%f
        assert all(not t for t in v[:3])

    # A residue-field norm certificate eliminates each remaining
    # characteristic-zero irreducible factor, including nonreal embeddings.
    prime=1009
    def red(v):
        return int(v.numerator)*pow(int(v.denominator),-1,prime)%prime
    for degree,extension in ((3,1),(32,31)):
        f,_=factors[degree]
        ac,bc=af%f,bf%f
        mod=fmpz_mod_poly_ctx(prime)([red(v) for v in f.coeffs()])
        facs=[fac for fac,m in mod.factor()[1] if fac.degree()==extension and m==1]
        assert facs
        if degree==3:
            fac=next(fac for fac in facs if int(fac[0])==872)
        else:
            assert len(facs)==1
            fac=facs[0]
        field=fq_default_ctx(modulus=fac,var="y")
        pol=fq_default_poly_ctx(field)
        def elem(v):return field([red(t) for t in v.coeffs()])
        x=pol([0,1])
        p0=x**3+elem(ac)*x*x+elem(bc)*x+field.gen()
        d5,d6=[pol([red(fq_rat(t.nth(i))) for i in range(t.degree()+1)])
               for t in (D5,D6)]
        r0,r1,r2=[t%p0 for t in (d6,d5,x*d6)]
        det=r0[0]*r1[1]-r0[1]*r1[0]
        assert det
        tau=(r2[0]*r1[1]-r2[1]*r1[0])/det
        kap=(r0[0]*r2[1]-r0[1]*r2[0])/det
        T=(x-tau)*d6-kap*d5
        assert not T%p0
        V=T//p0
        assert V.degree()==4
        # q=V/(X-xi) over the quartic algebra, represented by its
        # synthetic-division coefficients, with xi denoted by y here.
        y=x
        q=[(V[1]+y*V[2]+y*y*V[3]+y**3)%V,
           (V[2]+y*V[3]+y*y)%V,(V[3]+y)%V,pol([1])]
        H=[pol([]) for _ in range(6)]
        for i,u in enumerate(q):
            H[i+2]=(H[i+2]+u)%V
            H[i+1]=(H[i+1]-u)%V
        K=[pol([])]+[(-v*field(pow(i+1,-1,prime)))%V for i,v in enumerate(H)]
        K[0]=(-sum(K[1:],pol([])))%V
        def remq(v):
            v=v[:]
            for i in range(len(v)-1,2,-1):
                for j in range(3):
                    v[i-3+j]=(v[i-3+j]-v[i]*q[j])%V
            return v[:3]
        kr=remq(K)
        dr=remq([pol([d6[i]]) for i in range(7)])
        minor=(kr[0]*dr[1]-kr[1]*dr[0])%V
        assert minor.gcd(V).degree()==0
    print("Two splits, both endpoints split: all four characteristic factors excluded.")


def jacobi_quotient(f,D5,D6):
    """Coordinates modulo span(X D6,D6,D5), in ascending degrees 0..4."""
    f=sp.Poly(sp.expand(f),X)
    for v in (X*D6,D6,D5):
        f=sp.Poly(sp.expand(f.as_expr()-f.nth(sp.degree(v,X))*v),X)
    assert f.degree()<=4
    return sp.Matrix([f.nth(j) for j in range(5)])


def maximal_minor_gcd(mat,parameter):
    assert mat.rows>=mat.cols
    return reduce(sp.gcd,[
        sp.Poly(sp.expand(mat[list(inds),:].det(method="domain-ge")),
                parameter,domain=sp.QQ)
        for inds in combinations(range(mat.rows),mat.cols)])


def check_end_center_binomials():
    """Six coprime-linear and eight proportional endpoint-center cases."""
    a=sp.Symbol("a")
    D5,D6=[sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic().as_expr()
           for n in (5,6)]

    def project(f):return jacobi_quotient(f,D5,D6)

    def projected(cols):
        return sp.Matrix.hstack(*(project(f) for f in cols))

    def max_minor_gcd(mat):return maximal_minor_gcd(mat,a)

    # For endpoint center zero, the scalar fifth is a binomial of this
    # form, with a nonzero zero at the complete left label (six-split)
    # or at one (eight-split). Reflection handles center one.
    cases=[(m,d) for m in range(1,5) for d in range(1,6-m)]
    surviving_eight={}
    for m,d in cases:
        G=X**m*(X**d-a**d)
        F=primitive(G)

        # Six splits: complete right endpoint 1, left complete a.
        # F-ell G lies in the three-dimensional Jacobi pencil.
        g=max_minor_gcd(projected([G,X*G,X**2*G,F]))
        assert g==sp.Poly(a**max(2,d),a,domain=sp.QQ), (m,d,g)

        # Six splits: complete left endpoint 1, right complete a.
        # Here alpha is fixed by F(1), and multiply the divided
        # primitive identity by the right complete factor.
        G=G.subs(a,1)
        F=F.subs(a,1)
        f,rem=sp.div(G,X-1,X)
        assert rem==0
        alpha=F.subs(X,1)/D6.subs(X,1)
        B,rem=sp.div(F-alpha*D6,X-1,X)
        assert rem==0
        mat=projected([(X-a)*X**j*f for j in range(3)]+[(X-a)*B])
        assert max_minor_gcd(mat)==sp.Poly(1,a,domain=sp.QQ)

        # Eight splits: p,q are proportional, with the common root 1.
        # Remaining factor g is 1 or X-a. The coefficient S is unique
        # whenever prescribed by the projected primitive equation.
        mat=projected([X**j*f for j in range(4)])
        assert mat.rank()==4
        det1=sp.factor(mat.row_join(project(F)).det(method="domain-ge"))
        det2=sp.Poly(sp.expand(
            mat.row_join(project((X-a)*F)).det(method="domain-ge")),a)
        if d==1:
            assert det1==0 and det2.is_zero
            # Both exact solutions cancel F completely after multiplying
            # by the remaining factor, leaving a forbidden Jacobi hull.
            assert sp.rem(F,f,X)==0 and sp.degree(sp.div(F,f,X)[0],X)<=2
            continue
        assert det1!=0 and det2.degree()==1
        r=-det2.nth(0)/det2.nth(1)
        if d==2:
            assert r==-1
            h,rem=sp.div((X-r)*F,f,X)
            assert rem==0 and sp.degree(h,X)<=3
            continue

        surviving_eight[m,d]=r
        assert r not in (0,1) and f.subs(X,r)!=0
        g=X-r
        S=sum(v*X**j for j,v in enumerate(
            mat.gauss_jordan_solve(project(g*F))[0]))
        B=sp.expand(g*F-f*S)
        assert project(B).is_zero_matrix
        # T_* is a nonzero multiple of the seven-proper-clock hull.
        # Product of the two actual cubic levels requires
        # -f^2-f Sigma g-pi D6 g^2=(v X+w)T_*.
        T=B-a*g*D6
        polys=[f*g*X**j for j in range(4)]+[D6*g*g,T,X*T,f*f]
        mat=sp.Matrix([[sp.Poly(v,X).nth(j) for v in polys]
                       for j in range(9)])
        assert max_minor_gcd(mat)==sp.Poly(1,a,domain=sp.QQ)

    assert surviving_eight=={
        (1,3):-sp.Rational(1099,622),
        (1,4):-sp.Rational(856048,151879),
        (2,3):-sp.Rational(206,133)}
    # Remaining six splits with a common linear factor: both p,q must
    # be quadratic (their own complete root must be double if shared).
    # If endpoint 1 is split, the common factor is X-1, the complete
    # left label must be -1, and d is even.
    for m,d in cases:
        if d%2:
            continue
        G=X**m*(X**d-1)
        F=primitive(G)
        f=sp.div(G,X-1,X)[0]
        alpha=F.subs(X,-1)/D6.subs(X,-1)
        mat=projected([(X-a)*X**j*f for j in range(3)]
                      +[(X-a)*(F-alpha*D6)])
        assert max_minor_gcd(mat)==sp.Poly(1,a,domain=sp.QQ)

    # If endpoint 1 is complete, first eliminate the unknown shared
    # clock r from the five augmented minors affine in r.
    r=sp.Symbol("r")
    witness={
        (1,2,True):(1009,868,322,566),
        (1,3,False):(1013,689,879,477),
        (1,3,True):(1009,232,74,283),
        (1,4,False):(1013,350,964,681),
        (1,4,True):(1013,973,151,600),
        (2,2,True):(1019,31,636,467),
        (2,3,False):(1009,195,123,401),
        (2,3,True):(1009,853,350,496),
        (3,2,True):(1013,104,650,777)}
    used=set()

    def affine_minors(mat):
        polys=[sp.Poly(sp.expand(mat[list(inds),:].det(method="domain-ge")),r)
               for inds in combinations(range(5),4)]
        assert all(v.degree()<=1 for v in polys)
        return [(v.nth(0),v.nth(1)) for v in polys]

    for m,d in cases:
        for left in (False,True):
            G=X**m*(X**d-(1 if left else a**d))
            F=primitive(G)
            if left:
                f=sp.div(G,X-1,X)[0]
                alpha=F.subs(X,1)/D6.subs(X,1)
                B=sp.div(F-alpha*D6,X-1,X)[0]
                mat=projected([(X-a)*X**j*f for j in range(3)]
                              +[(X-a)*(X-r)*B])
            else:
                mat=projected([G,X*G,X**2*G,(X-r)*F])
            pairs=affine_minors(mat)
            if d==1:
                target=(a**(4-m)*(a-1)*(r-1) if left else a*a*(r-a))
                assert any((c or e) and sp.cancel((c+e*r)/target).is_Rational
                           for c,e in pairs)
                assert max_minor_gcd(mat[:,:3])==sp.Poly(1,a,domain=sp.QQ)
                # r=1 or r=a respectively; ell=F/X^m is then the
                # unique projected solution, leaving a forbidden D6 factor.
                assert sp.rem(F,X**m,X)==0
                assert sp.degree(sp.div(F,X**m,X)[0],X)<=2
                continue
            projected_gcd=reduce(sp.gcd,[
                sp.Poly(sp.expand(c*e-d0*b),a,domain=sp.QQ)
                for (c,d0),(b,e) in combinations(pairs,2)])
            assert not projected_gcd.is_zero
            factors=[f for f,_ in projected_gcd.factor_list()[1]
                     if f.degree()>1 or f.eval(0)!=0]
            key=(m,d,left)
            if key not in witness:
                assert not factors
                continue
            assert len(factors)==1 and factors[0].degree()==(5 if left else d)
            factor=factors[0]
            prime,av,rv,expected=witness[key]
            used.add(key)

            def red(t):
                t=sp.Rational(t)
                return int(t.p)*pow(int(t.q),-1,prime)%prime

            assert red(factor.eval(av))==0
            values=[(red(c.subs(a,av)),red(e.subs(a,av))) for c,e in pairs]
            assert any(e for c,e in values)
            assert all((c+e*rv)%prime==0 for c,e in values)
            mm=mat.subs({a:av,r:rv}).applyfunc(red)
            inds=next(inds for inds in combinations(range(5),3)
                      if int(mm[list(inds),:3].det())%prime)
            ell=mm[list(inds),:3].inv_mod(prime)*mm[list(inds),3]
            assert all(int(v)%prime==0 for v in mm[:,:3]*ell-mm[:,3])

            def pp(v):
                return sp.Poly.from_list(
                    [red(t) for t in sp.Poly(v,X).all_coeffs()],X,modulus=prime)
            GG,FF=pp(G.subs(a,av)),pp(F.subs(a,av))
            xx=pp(X);g=xx-rv;dd=pp(D6)
            aa=1 if left else av
            alpha=int(FF.eval(aa))*pow(int(dd.eval(aa))%prime,-1,prime)%prime
            f=GG.exquo(xx-aa)
            ll=pp(sum(int(v)%prime*X**j for j,v in enumerate(ell)))
            if left:
                Q=g*(FF-alpha*dd).exquo(xx-1)-f*ll
            else:
                Q=(g*(FF-alpha*dd)-GG*ll).exquo(xx-av)
            assert Q.degree()==6 and Q.eval(rv)!=0
            polys=[f*g*xx**j for j in range(4)]+[dd*g*g]+[
                Q*xx**j for j in range(3)]+[f*f]
            D=sp.Matrix([[v.nth(j) for v in polys] for j in range(9)])
            assert int(D.det(method="domain-ge"))%prime==expected
    assert used==set(witness)
    print("Endpoint-center binomials: all six- and eight-split "
          "configurations excluded.")


def check_proper_center_zero_axis():
    """Exclude zero terminal-axis coefficient for all surviving six splits."""
    t=sp.Symbol("t")
    D5,D6=[sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic().as_expr()
           for n in (5,6)]

    def project(f):return jacobi_quotient(f,D5,D6)

    def matrix(cols):
        return sp.Matrix.hstack(*(project(f) for f in cols))

    def templates():
        for j0 in range(2,6):
            for n in range(j0+1,7):
                c={j0:sp.S.One}
                for j in range(j0+1,n+1):
                    c[j]=sp.factor(c[j-1]*(j-1-j0
                        -sp.Rational((n+1)*(n-j0),j))/(j-j0))
                F=sum(c[j]*t**(n-j)*X**j for j in c)
                G=sp.diff(F,X)
                root=sp.Poly(G.subs(X,1),t,domain=sp.QQ).monic()
                yield j0,n,F,G,root

    for j0,n,F,G,root in templates():
        # Six splits with complete left 0 and complete right 1:
        # (X-t)(F-ell G)/X lies in the Jacobi pencil.
        M=matrix([(X-t)*X**j*sp.div(G,X,X)[0] for j in range(3)]
                 +[(X-t)*sp.div(F,X,X)[0]])
        assert maximal_minor_gcd(M,t)==sp.Poly(t*t,t,domain=sp.QQ)

    # Six shared-factor splits with both endpoints complete.
    r=sp.Symbol("r")

    def affine(M):
        v=[sp.Poly(sp.expand(M[list(i),:].det(method="domain-ge")),r)
           for i in combinations(range(5),4)]
        assert all(p.degree()<=1 for p in v)
        pairs=[(p.nth(0),p.nth(1)) for p in v]
        gcd=reduce(sp.gcd,[sp.Poly(sp.expand(c*e-d*b),t,domain=sp.QQ)
             for (c,d),(b,e) in combinations(pairs,2)])
        return gcd,pairs

    for j0,n,F,G,root in templates():
        # Correct endpoint placement: Q=(gF-G ell)/X must have
        # degree six and Q(0) nonzero. Thus n=6 and j0=2.
        if (j0,n)!=(2,6):
            continue
        h=sp.div(G,X,X)[0]
        M=matrix([(X-t)*X**j*h for j in range(3)]
                 +[(X-t)*(X-r)*sp.div(F,X,X)[0]])
        gcd,pairs=affine(M)
        factors=[f for f,_ in gcd.factor_list()[1]
                 if f.eval(0)!=0 and f.eval(1)!=0]
        assert len(factors)==1 and factors[0].degree()==12
        prime,tv,rv=1009,500,344

        def red(v):
            v=sp.Rational(v)
            return int(v.p)*pow(int(v.q),-1,prime)%prime
        assert red(factors[0].eval(tv))==0
        values=[(red(c0.subs(t,tv)),red(e.subs(t,tv))) for c0,e in pairs]
        assert any(e for c0,e in values)
        assert all((c0+e*rv)%prime==0 for c0,e in values)
        mm=M.subs({t:tv,r:rv}).applyfunc(red)
        inds=next(i for i in combinations(range(5),3)
                  if int(mm[list(i),:3].det())%prime)
        ell=mm[list(inds),:3].inv_mod(prime)*mm[list(inds),3]
        assert all(int(v)%prime==0 for v in mm[:,:3]*ell-mm[:,3])

        def pp(v):
            return sp.Poly.from_list(
                [red(c0) for c0 in sp.Poly(v,X).all_coeffs()],
                X,modulus=prime)
        xx=pp(X);g=xx-rv;dd=pp(D6)
        GG,FF=pp(G.subs(t,tv)),pp(F.subs(t,tv))
        ll=pp(sum(int(v)%prime*X**j for j,v in enumerate(ell)))
        Q=(g*FF-GG*ll).exquo(xx)
        assert Q.degree()==6
        f=GG.exquo(xx)
        cols=[f*g*xx**j for j in range(4)]+[dd*g*g]+[
            Q*xx**j for j in range(3)]+[f*f]
        mat=sp.Matrix([[v.nth(j) for v in cols] for j in range(9)])
        assert int(mat.det(method="domain-ge"))%prime==147
    print("Proper-center zero-axis: all surviving complete-endpoint "
          "configurations require the terminal axis.")


def joint_moment_rows(left_factor,right_factor,nleft,nright,t):
    """The nine paid physical pairings of shifted fifth descendants."""
    def J(v):
        return sum(c*X**(i[0]+1)/(i[0]+1)
                   for i,c in sp.Poly(sp.expand(v),X).terms())

    def K(v):
        F=J(v)
        return F.subs(X,1)-F

    def I(v):return J(v).subs(X,1)

    D=X-t
    columns=[]
    for i in range(nleft):
        for j in range(nright):
            G=left_factor*X**i
            H=right_factor*X**j
            col=[I(D*G*v) for v in
                 (H,X*H,K(H),X**2*H,X*K(H),K(X*H))]
            col.extend([I(G*K(D*H)),I(G*X*K(D*H)),I(G*K(X*D*H))])
            columns.append(col)
    return sp.Matrix(columns).T


def homogeneous_pencil_certificate(rows,t,nleft,nright,schedule,prime=1009,
                                   exception=None):
    """Certify no projective bilinear solution at any finite t.

    Rows describe bilinear equations affine in t. Multiply each by all
    bihomogeneous monomials of the specified complementary degrees.
    Every nonzero left/right pair gives a nonzero homogeneous evaluation
    vector. Select square minors and prove they have no common zero
    over characteristic zero by degree-preserving modular gcd.
    """
    from flint import nmod_mat,nmod_poly,fmpq_mat
    from itertools import product
    from random import Random

    def monomials(n,d):
        if n==1:return [(d,)]
        return [(j,*m) for j in range(d+1) for m in monomials(n-1,d-j)]

    integer_rows=[]
    for row in rows.tolist():
        coeffs=[sp.Poly(v,t,domain=sp.QQ) for v in row]
        assert all(v.degree()<=1 for v in coeffs)
        den=sp.ilcm(*[sp.denom(c) for p in coeffs for c in p.all_coeffs()])
        integer_rows.append([(int(den*p.nth(0)),int(den*p.nth(1)))
                             for p in coeffs])

    def pencil(a,b):
        cols=list(product(monomials(nleft,a),monomials(nright,b)))
        index={v:i for i,v in enumerate(cols)}
        A=[];B=[]
        for row in integer_rows:
            for l,r in product(monomials(nleft,a-1),monomials(nright,b-1)):
                v0=[0]*len(cols);v1=[0]*len(cols)
                for i,j in product(range(nleft),range(nright)):
                    m=list(l);m[i]+=1;n=list(r);n[j]+=1
                    k=index[tuple(m),tuple(n)]
                    v0[k],v1[k]=row[nright*i+j]
                A.append(v0);B.append(v1)
        return A,B

    def evaluated(A,B,c):
        return nmod_mat([[(u+c*v)%prime for u,v in zip(ar,br)]
                         for ar,br in zip(A,B)],prime)

    def determinant_poly(A,B,degree):
        # Newton forward interpolation, exact in F_prime[t].
        assert degree<prime
        vals=[int(evaluated(A,B,c).det()) for c in range(degree+1)]
        F=nmod_poly([],prime);q=nmod_poly([1],prime);x=nmod_poly([0,1],prime)
        for j in range(degree+1):
            F+=vals[0]*q
            vals=[(v-u)%prime for u,v in zip(vals,vals[1:])]
            if j<degree:q=q*(x-j)*pow(j+1,-1,prime)
        return F

    def truncated_nullity(A,B,k):
        # Multiplication by A+s B on column vectors modulo s^k.
        # Its nullity is a lower bound on the determinant valuation,
        # by the Smith form over the formal-power-series DVR.
        n=len(A)
        Z=[0]*n
        C=[]
        for i in range(k):
            for row in range(n):
                C.append([u for j in range(k) for u in
                          (A[row] if i==j else B[row] if i==j+1 else Z)])
        return n*k-fmpq_mat(C).rank()

    rng=Random(20261223)
    gcd=None
    results=[]
    guard=False
    for a,b,center in schedule:
        A,B=pencil(a,b)
        order=list(range(len(A)));rng.shuffle(order)
        A=[A[i] for i in order];B=[B[i] for i in order]
        rr,rank=evaluated(A,B,center).transpose().rref()
        assert rank==len(A[0])
        inds=[next(j for j in range(len(A)) if rr[i,j]) for i in range(rank)]
        A=[A[i] for i in inds];B=[B[i] for i in inds]
        degree=fmpq_mat(B).rank()
        F=determinant_poly(A,B,degree)
        assert not F.is_zero()
        reduced_degree=F.degree()
        exact_degree=None
        if not guard:
            # Reverse the pencil at infinity. The exact truncated
            # nullity bounds the determinant degree from above; the
            # modular degree gives the matching lower bound.
            exact_degree=rank-truncated_nullity(B,A,2)
            assert exact_degree==reduced_degree
            guard=True
            if exception is not None:
                point,multiplicity,steps=exception
                C=[[u+point*v for u,v in zip(ar,br)] for ar,br in zip(A,B)]
                assert truncated_nullity(C,B,steps)>=multiplicity
                factor=nmod_poly([-point,1],prime)**multiplicity
                assert (F%factor).is_zero()
                F=F//factor
                assert F(point)!=0
        gcd=F if gcd is None else gcd.gcd(F)
        results.append((rank,degree,reduced_degree,gcd.degree(),exact_degree))
    # A common primitive factor over Q would retain its degree modulo
    # prime because one whole determinant retains its exact degree.
    assert guard and gcd.degree()==0
    return results


def check_double_anchored_joint_moments():
    """Nine physical moments exclude two nonzero double-anchored fifths."""
    t=sp.Symbol("t")
    P=X*(X-1)
    rows=joint_moment_rows(P,P,4,4,t)
    results=homogeneous_pencil_certificate(
        rows,t,4,4,[(2,2,0),(2,2,1),(2,2,2),(3,2,505)])
    assert results==[(100,79,68,68,68),
                     (100,76,70,45,None),
                     (100,80,74,45,None),
                     (200,163,158,0,None)]
    print("Double-anchored joint moments: four pencil minors, "
          "degree-preserving modular gcd 1.")


def check_one_split_endpoint_joint_moments():
    """Exclude split zero / complete right one in the proper-center chart."""
    t=sp.Symbol("t")
    P=X*(X-1)
    rows=joint_moment_rows(X,P,5,4,t)
    # One extra Jacobi moment, proved from the five proper split clocks.
    extra=[sp.Rational(1,i+j+4)-(1+t)*sp.Rational(1,i+j+3)
           +t*sp.Rational(1,i+j+2) for i in range(5) for j in range(4)]
    rows=rows.col_join(sp.Matrix([extra]))
    results=homogeneous_pencil_certificate(
        rows,t,5,4,[(3,2,0),(3,2,2)],exception=(1,20,5))
    assert results==[(350,288,274,254,274),
                     (350,293,286,0,None)]
    print("One split endpoint: two pencil minors, "
          "degree-preserving gcd 1 after removing the exceptional endpoint.")


def correct_coprime_pencil(a,b,primitive_minors,mode="coprime",reflected=False):
    """Sparse integer polynomial coefficient matrix in the center variable.

    Special shared-factor cases: mode="left" means g=X; "center"
    means g=X-t. Reflected primitive rows use the reflected h*.
    """
    from itertools import product
    t=sp.Symbol("t")
    rows=joint_moment_rows(X,X-1,5,5,t)
    F=[primitive(X**(i+1)) for i in range(5)]
    K=[-primitive((X-1)*X**j) for j in range(5)]
    K=[v-v.subs(X,1) for v in K]
    assert mode in ("coprime","left","center")
    root=0 if mode=="left" else t
    def evaluation(j):
        return int(j==4) if mode=="coprime" else root**j
    calibration=[sp.div(F[i],X,X)[0].subs(X,t)*evaluation(j)
                 -sp.div(K[j],X-1,X)[0].subs(X,t)*evaluation(i)
                 for i in range(5) for j in range(5)]
    rows=rows.col_join(sp.Matrix([calibration]))

    def monomials(n,d):
        if n==1:return [(d,)]
        return [(j,*m) for j in range(d+1) for m in monomials(n-1,d-j)]

    cols=list(product(monomials(5,a),monomials(5,b)))
    index={v:i for i,v in enumerate(cols)}
    A=[];types=[]
    for i,row in enumerate(rows.tolist()):
        pp=[sp.Poly(v,t,domain=sp.QQ) for v in row]
        den=sp.ilcm(*[sp.denom(c) for p in pp for c in p.all_coeffs()])
        pp=[tuple(int(den*p.nth(j)) for j in range(p.degree()+1))
            if not p.is_zero else () for p in pp]
        for l,r in product(monomials(5,a-1),monomials(5,b-1)):
            d={}
            for j,k in product(range(5),repeat=2):
                m=list(l);m[j]+=1;n=list(r);n[k]+=1
                if pp[5*j+k]:d[index[tuple(m),tuple(n)]]=pp[5*j+k]
            A.append(d);types.append(1 if i<9 else (9 if mode=="center" else 5))
    if primitive_minors:
        assert (b if reflected else a)>=4
        D5,D6=[sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic().as_expr()
               for n in (5,6)]
        hv=sp.symbols("h0:5")
        h=sum(hv[i]*X**i for i in range(5))
        f=primitive(X*h)
        tc=1-t if reflected else t
        rc=1-root if reflected else root
        g=1 if mode=="coprime" else X-rc
        M=sp.Matrix.hstack(*[
            jacobi_quotient((X-tc)*X**j*h,D5,D6) for j in range(3)],
            jacobi_quotient((X-tc)*g*f/X,D5,D6))
        for inds in combinations(range(5),4):
            p=sp.Poly(sp.expand(M[list(inds),:].det(method="domain-ge")),
                      *hv,t,domain=sp.QQ).clear_denoms()[1]
            d=5 if mode=="center" else 4
            if reflected:
                p=sp.Poly(p.as_expr().subs({
                    hv[i]:(-1)**i*sum(sp.binomial(j,i)*hv[j]
                                     for j in range(i,5))
                    for i in range(5)},simultaneous=True),
                    *hv,t,domain=sp.QQ).clear_denoms()[1]
            dd={}
            for m,c in p.terms():dd.setdefault(m[:5],[0]*(d+1))[m[-1]]=int(c)
            if reflected:
                for l,r in product(monomials(5,a),monomials(5,b-4)):
                    A.append({index[l,tuple(i+j for i,j in zip(m,r))]:tuple(v)
                              for m,v in dd.items()})
                    types.append(d)
            else:
                for l,r in product(monomials(5,a-4),monomials(5,b)):
                    A.append({index[tuple(i+j for i,j in zip(m,l)),r]:tuple(v)
                              for m,v in dd.items()})
                    types.append(d)
    assert all(len(v)<=d+1 for row,d in zip(A,types) for v in row.values())
    return A,types,len(cols)


def evaluate_sparse_pencil(A,n,t,prime):
    from flint import nmod_mat
    M=nmod_mat(len(A),n,prime)
    powers=[pow(t,k,prime) for k in range(max(len(v) for row in A for v in row.values()))]
    for i,row in enumerate(A):
        for j,v in row.items():
            M[i,j]=sum(c*w for c,w in zip(v,powers))%prime
    return M


def select_sparse_minor(A,n,t,prime=1009):
    rr,rank=evaluate_sparse_pencil(A,n,t,prime).transpose().rref()
    assert rank==n
    return [next(j for j in range(len(A)) if rr[i,j]) for i in range(n)]


def sparse_determinant_poly(A,degree,prime):
    from flint import nmod_poly
    assert degree<prime
    A=[{j:tuple(c%prime for c in v) for j,v in row.items()} for row in A]
    n=len(A)
    vals=[int(evaluate_sparse_pencil(A,n,c,prime).det())
          for c in range(degree+1)]
    F=nmod_poly([],prime);q=nmod_poly([1],prime);x=nmod_poly([0,1],prime)
    for j in range(degree+1):
        F+=vals[0]*q
        vals=[v-u for u,v in zip(vals,vals[1:])]
        if j<degree:q=q*(x-j)*pow(j+1,-1,prime)
    return F


def local_determinant_order_lower(A,types,location,goal,prime):
    """Exact row dependencies and division by the local parameter.

    location='infinity' reverses each row by its stated degree bound.
    Finite locations are integers. Every verified zero constant row
    permits division by the local parameter, proving a determinant
    valuation lower bound. Modular ranks only select exact dependencies.
    """
    from flint import nmod_mat,fmpq_mat,fmpz_mat
    from math import comb,gcd,lcm
    n=len(A);degree=max(types)
    rows=[]
    for i,row in enumerate(A):
        rr=[[0]*n for _ in range(degree+1)]
        for j,v in row.items():
            if location=="infinity":
                for k,c in enumerate(v):rr[types[i]-k][j]=c
            else:
                for k,c in enumerate(v):
                    for l in range(k+1):
                        rr[l][j]+=comb(k,l)*location**(k-l)*c
        rows.append(rr)
    val=0
    while val<goal:
        L=[row[0] for row in rows]
        rr,rank=nmod_mat(L,prime).transpose().rref()
        basis=[next(j for j in range(n) if rr[i,j]) for i in range(rank)]
        bset=set(basis)
        dep=[i for i in range(n) if i not in bset]
        assert dep
        B0=[L[i] for i in basis];D0=[L[i] for i in dep]
        rr,rk=nmod_mat(B0,prime).rref()
        assert rk==rank
        cols=[next(j for j in range(n) if rr[i,j]) for i in range(rank)]
        sq=fmpq_mat([[row[j] for j in cols] for row in B0])
        rhs=fmpq_mat([[row[j] for j in cols] for row in D0])
        C=sq.transpose().solve(rhs.transpose()).transpose()
        Cint=[];den=[]
        for i in range(len(dep)):
            d=lcm(*(int(C[i,j].denominator) for j in range(rank)))
            den.append(d);Cint.append([int(C[i,j]*d) for j in range(rank)])
        CI=fmpz_mat(Cint)
        chk=CI*fmpz_mat(B0)
        assert all(chk[i,j]==den[i]*D0[i][j]
                   for i in range(len(dep)) for j in range(n))
        val+=len(dep)
        if val>=goal:break
        new=[[] for _ in dep]
        for k in range(1,degree+1):
            product=CI*fmpz_mat([rows[i][k] for i in basis])
            for i,di in enumerate(dep):
                new[i].append([int(den[i]*rows[di][k][j]-product[i,j])
                               for j in range(n)])
        for i,di in enumerate(dep):
            g=gcd(*(c for rr in new[i] for c in rr))
            assert g
            rows[di]=[[c//g for c in rr] for rr in new[i]]+[[0]*n]
    return val


def check_correct_coprime_center_finiteness():
    """Fast rank checkpoints for the correct coprime chart."""
    for a,b,c in [(4,2,2),(4,3,505)]:
        A,types,n=correct_coprime_pencil(a,b,True)
        inds=select_sparse_minor(A,n,c)
        if c==2:
            assert n==1050
            bounds=[types[i] for i in inds]
            assert [bounds.count(d) for d in (1,5,4)]==[980,55,15]
            assert sum(bounds)==1315
        else:
            assert c==pow(2,-1,1009) and n==2450
    print("Correct coprime centers: nonzero degree-at-most-1315 "
          "pencil minor; center 1/2 excluded.")


def check_correct_coprime_center_exclusion():
    """Exclude the last coprime-linear proper-center configuration."""
    check_correct_shared_special_center_exclusions("coprime")


def check_correct_shared_special_center_exclusions(mode):
    """Exclude the coprime chart and the two special shared-root charts."""
    from flint import nmod_poly
    prime=65521
    x=nmod_poly([0,1],prime)

    def selected(a,b,prim,ref=False):
        A,types,n=correct_coprime_pencil(a,b,prim,mode,ref)
        inds=select_sparse_minor(A,n,2)
        return [A[i] for i in inds],[types[i] for i in inds],n

    small,types,n=selected(5,1,False)
    bound=sum(types)
    if mode=="coprime":
        assert n==630 and bound==910
        deg,e0,e1=660,148,148
    elif mode=="left":
        assert n==630 and bound==910
        assert types.count(1)==560 and types.count(5)==70
        deg,e0,e1=684,193,50
    else:
        assert mode=="center" and n==630 and bound==1190
        deg,e0,e1=940,185,185
    F=sparse_determinant_poly(small,bound,prime)
    assert F.degree()==deg
    assert local_determinant_order_lower(
        small,types,"infinity",bound-deg,prime)==bound-deg
    assert local_determinant_order_lower(small,types,0,e0,prime)==e0
    assert local_determinant_order_lower(small,types,1,e1,prime)==e1
    factor=x**e0*(x-1)**e1
    assert (F%factor).is_zero()
    F=F//factor
    assert F.degree()==deg-e0-e1 and F(0)!=0 and F(1)!=0
    print("Center chart",mode,": exact degree and endpoint guards passed.",
          flush=True)
    big,types,n=selected(4,2,True)
    assert n==1050 and sum(types)==(1550 if mode=="center" else 1315)
    B=sparse_determinant_poly(big,sum(types),prime)
    assert B.degree()=={"coprime":906,"left":930,"center":1141}[mode]
    if mode=="left":
        assert [types.count(d) for d in (1,5,4)]==[980,55,15]
        other,types,n=selected(2,4,True,True)
        assert n==1050 and sum(types)==1315
        assert [types.count(d) for d in (1,5,4)]==[980,55,15]
        R=sparse_determinant_poly(other,sum(types),prime)
        assert R.degree()==1013
        assert F.gcd(B).gcd(R).degree()==0
    else:
        R=nmod_poly([],prime)
        for j in range(B.degree(),-1,-1):R=R*(1-x)+B[j]
        half=pow(2,-1,prime)
        assert F.gcd(B).gcd(R)==(x-half)**16
        A,_,n=correct_coprime_pencil(4,3,True,mode)
        assert n==2450 and evaluate_sparse_pencil(A,n,half,prime).rank()==n
    print("Center chart",mode,": exact characteristic-zero exclusion.",
          flush=True)


def homogeneous_monomials(n,d):
    """Coefficient tuples in the common, last-coordinate-first order."""
    if n==1:
        return [(d,)]
    return [(j,*m) for j in range(d+1)
            for m in homogeneous_monomials(n-1,d-j)]


def homogeneous_slice_plan(nleft,nright,lgrade,rgrade,left):
    """Lift a bihomogeneous degree by one and record shared slices.

    A monomial can have several representations as a coordinate times
    a monomial of the old degree.  Return one representative and every
    equality between its other representations and that representative.
    The plan depends only on degrees, not on the field or moment matrix.
    """
    from itertools import product
    old=list(product(homogeneous_monomials(nleft,lgrade),
                     homogeneous_monomials(nright,rgrade)))
    new=list(product(homogeneous_monomials(nleft,lgrade+left),
                     homogeneous_monomials(nright,rgrade+(not left))))
    index={v:i for i,v in enumerate(old)}
    chosen=[];overlaps=[]
    for l,w in new:
        choices=[]
        for j,m in enumerate(l if left else w):
            if not m:
                continue
            v=list(l if left else w);v[j]-=1
            i=index[tuple(v),w] if left else index[l,tuple(v)]
            choices.append((j,i))
        j0,i0=choices[0];chosen.append((j0,i0))
        overlaps.extend((j,i,j0,i0) for j,i in choices[1:])
    return chosen,overlaps


def grow_homogeneous_nullspace(Q,nleft,nright,lgrade,rgrade,left,prime):
    """Intersection of the coordinate-slice copies of a nullspace."""
    from flint import nmod_mat
    chosen,overlaps=homogeneous_slice_plan(
        nleft,nright,lgrade,rgrade,left)
    k=Q.ncols();width=nleft if left else nright
    rows=[]
    for j,i,j0,i0 in overlaps:
        row=[0]*(width*k)
        row[j*k:(j+1)*k]=[int(Q[i,c]) for c in range(k)]
        row[j0*k:(j0+1)*k]=[-int(Q[i0,c]) for c in range(k)]
        rows.append(row)
    R=nmod_mat(rows,prime) if rows else nmod_mat(0,width*k,prime)
    N,nk=R.nullspace()
    B=nmod_mat([[N[i,j] for j in range(nk)]
                for i in range(width*k)],prime)
    assert R*B==nmod_mat(R.nrows(),nk,prime)
    blocks=[Q*nmod_mat([[B[j*k+i,c] for c in range(nk)]
                       for i in range(k)],prime) for j in range(width)]
    return nmod_mat([[blocks[j][i,c] for c in range(nk)]
                     for j,i in chosen],prime)


def check_shared_generic_center_finiteness(center=2):
    """The generic shared chart has only finitely many possible centers.

    A projective coefficient matrix in the two quartics and shared
    root has full column rank at t=2 modulo 1009. Work in the
    70-dimensional nullspace of the physical moment block rather
    than allocating its five repeated copies.
    """
    from flint import nmod_mat
    from itertools import product
    prime=1009
    assert center in (2,pow(2,-1,prime))
    a=b=4
    r=sp.Symbol("r")
    monomials=homogeneous_monomials
    def red(v):
        v=sp.Rational(v)
        return int(v.p)*pow(int(v.q),-1,prime)%prime

    cols=list(product(monomials(5,a),monomials(5,b)))
    n=len(cols);assert n==4900
    index={v:i for i,v in enumerate(cols)}
    physical=joint_moment_rows(X,X-1,5,5,center)
    # The physical constructor uses coefficient indices 0 through 4;
    # monomials(5,1) enumerates the unit monomials in reverse order.
    base=list(product(monomials(5,1),monomials(5,1)))
    base_indices=[5*l.index(1)+w.index(1) for l,w in base]
    P=nmod_mat([[red(row[j]) for j in base_indices]
                for row in physical.tolist()],prime)
    N,k=P.nullspace()
    Q=nmod_mat([[N[i,j] for j in range(k)] for i in range(25)],prime)
    assert k==17 and P*Q==nmod_mat(P.nrows(),k,prime)

    lgrade=rgrade=1
    for left,dim in zip((True,False,True,False,True,False),
                        (35,53,65,69,70,70)):
        Q=grow_homogeneous_nullspace(Q,5,5,lgrade,rgrade,left,prime)
        lgrade+=left;rgrade+=not left
        assert Q.ncols()==dim
    k=Q.ncols()
    assert (lgrade,rgrade)==(a,b) and Q.nrows()==n and Q.rank()==k==70
    # Projection of the remaining coefficient rows can be performed
    # directly against this basis without a large dense matrix.
    def project(rows):
        rows=list(rows)
        M=nmod_mat(len(rows),k,prime)
        for i,row in enumerate(rows):
            for j in range(k):
                M[i,j]=sum(v*int(Q[c,j]) for c,v in row.items())%prime
        return M

    D5,D6=[sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic().as_expr()
           for n in (5,6)]
    hv=sp.symbols("h0:5");h=sum(hv[i]*X**i for i in range(5))
    f=primitive(X*h)
    def minors(tc,rc,reflected):
        M=sp.Matrix.hstack(*[
            jacobi_quotient((X-tc)*X**j*h,D5,D6) for j in range(3)],
            jacobi_quotient((X-tc)*(X-rc)*f/X,D5,D6))
        pols=[]
        for inds in combinations(range(5),4):
            v=sp.expand(M[list(inds),:].det(method="domain-ge"))
            if reflected:
                v=v.subs({hv[i]:(-1)**i*sum(sp.binomial(j,i)*hv[j]
                                              for j in range(i,5))
                          for i in range(5)},simultaneous=True)
            pols.append(sp.Poly(sp.expand(v),*hv,r))
        return pols
    left=minors(center,r,False)
    right=minors(1-center,1-r,True)
    def primitive_rows(j):
        for pol in left:
            for l,w in product(monomials(5,a-4),monomials(5,b)):
                yield {index[tuple(i+u for i,u in zip(m[:5],l)),w]:red(c)
                       for m,c in pol.terms() if m[-1]==j}
        for pol in right:
            for l,w in product(monomials(5,a),monomials(5,b-4)):
                yield {index[l,tuple(i+u for i,u in zip(m[:5],w))]:red(c)
                       for m,c in pol.terms() if m[-1]==j}
    B=[project(primitive_rows(j)) for j in range(2)]
    def bilinear(row):
        row=list(map(red,row))
        for l,w in product(monomials(5,a-1),monomials(5,b-1)):
            v={}
            for i,j in product(range(5),repeat=2):
                u=list(l);u[i]+=1;z=list(w);z[j]+=1
                if row[5*i+j]:v[index[tuple(u),tuple(z)]]=row[5*i+j]
            yield v
    # Independently check that the recursive basis annihilates
    # every original multiplied physical equation. This also
    # protects the coordinate ordering at all degrees.
    for row in physical.tolist():
        assert project(bilinear(row))==nmod_mat(1225,k,prime)

    F=[primitive(X**(i+1)) for i in range(5)]
    K=[-primitive((X-1)*X**j) for j in range(5)]
    K=[v-v.subs(X,1) for v in K]
    calibration=[sp.Poly(
        sp.div(F[i],X,X)[0].subs(X,center)*r**j
        -sp.div(K[j],X-1,X)[0].subs(X,center)*r**i,r)
        for i in range(5) for j in range(5)]
    C=[project(bilinear([v.nth(j) for v in calibration]))
       for j in range(5)]

    # Homogenize the root in (r:s), multiplying the linear
    # primitive rows by all cubics in these two coordinates.
    d=4;rows=[]
    for blocks in (C,B):
        m=blocks[0].nrows();e=len(blocks)-1
        for a0 in range(d-e+1):
            for i in range(m):
                row=[0]*(k*(d+1))
                for j,M in enumerate(blocks):
                    row[(a0+j)*k:(a0+j+1)*k]=[
                        int(M[i,l]) for l in range(k)]
                rows.append(row)
    assert len(rows)==4025 and k*(d+1)==350
    assert nmod_mat(rows,prime).rank()==350
    # 5*(4900-70) physical pivots, plus 350 other pivots.
    # Degree in the center at most 1 and 5, respectively.
    assert 5*(n-k)+350*5==25900
    print("Shared factor: "+("finite center set of degree at most 25900."
          if center==2 else "center 1/2 excluded for every shared root."),
          flush=True)

    # The actual second-primitive identities provide another
    # rank certificate for the finite center set. Projecting
    # away D6 after division by X gives four polynomial columns.
    # Their augmented maximal minors have center degree <=3.
    if center==2:
        def project_second(v):
            q=sp.Poly(sp.expand(v),X)
            q=sp.Poly(sp.expand(q.as_expr()-q.nth(6)*D6),X)
            assert q.degree()<=5
            return sp.Matrix([q.nth(j) for j in range(6)])
        def second_minors(tc,reflected):
            M=sp.Matrix.hstack(project_second((X-tc)*h),
                project_second((X-tc)*X*h),project_second((X-tc)*f/X),
                project_second(primitive(f)/X))
            pols=[]
            for inds in combinations(range(6),4):
                v=sp.expand(M[list(inds),:].det(method="domain-ge"))
                if reflected:
                    v=v.subs({hv[i]:(-1)**i*sum(sp.binomial(j,i)*hv[j]
                                        for j in range(i,5))
                              for i in range(5)},simultaneous=True)
                pols.append(sp.Poly(sp.expand(v),*hv))
            return pols
        left2=second_minors(center,False)
        right2=second_minors(1-center,True)
        def second_rows():
            for pol in left2:
                for l,w in product(monomials(5,a-4),monomials(5,b)):
                    yield {index[tuple(i+u for i,u in zip(m,l)),w]:red(c)
                           for m,c in pol.terms()}
            for pol in right2:
                for l,w in product(monomials(5,a),monomials(5,b-4)):
                    yield {index[l,tuple(i+u for i,u in zip(m,w))]:red(c)
                           for m,c in pol.terms()}
        S=project(second_rows())
        rows=[[int(B[j][i,l]) for j in range(2) for l in range(k)]
              for i in range(B[0].nrows())]
        for block in range(2):
            for i in range(S.nrows()):
                row=[0]*(2*k)
                row[block*k:(block+1)*k]=[int(S[i,l]) for l in range(k)]
                rows.append(row)
        assert S.nrows()==2100 and len(rows)==4900 and 2*k==140
        assert nmod_mat(rows,prime).rank()==140
        assert 2*(n-k)+140*4==10220
        print("With the second primitives: center degree at most 10220.",
              flush=True)


def check_distinct_center_one_pure_complete_origin():
    """The one-pure distinct-middle chart with complete zero and one."""
    a=sp.Symbol("a")
    P=X*(X-1)*(X-a)
    F=P**2
    D5,D6=[sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic().as_expr()
           for n in (5,6)]
    JF=primitive(F)
    integral=sp.Poly(sp.cancel(
        (JF.subs(X,a)*D6.subs(X,1)-a*JF.subs(X,1)*D6.subs(X,a))
        /(a*(a-1))),a).monic()
    M=(X-a)*sp.diff(P,X)
    cols=[sp.Poly(sp.rem(v,M,X),X) for v in (X*D6,D6,D5)]
    hull=sp.Poly(sp.Matrix([[q.nth(i) for q in cols]
                           for i in range(3)]).det(),a).monic()
    assert (integral.degree(),hull.degree())==(7,9)
    assert sp.gcd(integral,hull).degree()==0
    print("Distinct-center one-pure complete origin: exact gcd 1.")


def check_distinct_center_one_pure_split_origin():
    """Exclude the remaining one-pure distinct-center mask.

    Complete left labels are 1,a,b, split labels 0,z. Work with
    U=a+b and V=ab; all eliminations in Q[U,V] and the final
    residue-field nonvanishing argument in the degree-51 number field.
    """
    U,V,z=sp.symbols("U V z")
    P=(X-1)*(X**2-U*X+V)
    D5,D6=[sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic().as_expr()
           for n in (5,6)]

    def column(f,h=P):
        q=sp.Poly(sp.rem(sp.expand(f),sp.expand(h),X),X)
        return sp.Matrix([q.nth(i) for i in range(3)])
    A,B,D,C,DX=[column(f) for f in (
        primitive(P*X**2),primitive(P*X),D6,
        primitive(P*X**3),X*D6)]
    # JG = A-z B modulo P. Remove the scalar square correction
    # by its value at the complete label 1.
    AA=A-D*sum(A)/D6.subs(X,1)
    BB=B-D*sum(B)/D6.subs(X,1)
    L=sp.Matrix.hstack(C,D,DX).det()
    M=sp.Matrix.hstack(A,D,DX).det()
    def numerator(f):
        num,den=sp.fraction(sp.cancel(f))
        assert not den.free_symbols
        return sp.expand(num)
    eq=[sp.Poly(numerator(AA[i]-z*BB[i]),z) for i in (0,1)]
    eq.append(sp.Poly(numerator(L-z*M),z))
    assert all(q.degree()==1 for q in eq)

    # The three two-column minors eliminate the remaining split z.
    # Removing factors of the following polynomial is allowed because
    # a,b are distinct proper labels, neither zero nor one.
    forbidden=sp.Poly(V*(1-U+V)*(U**2-4*V),U,V,domain=sp.QQ)
    minors=[]
    for i,j in combinations(range(3),2):
        q=sp.Poly(eq[i].nth(0)*eq[j].nth(1)-
                  eq[j].nth(0)*eq[i].nth(1),U,V,domain=sp.QQ)
        while True:
            g=sp.gcd(q,forbidden)
            if g.total_degree()==0:break
            q=q.exquo(g)
        minors.append(q.as_expr())
    resultants=[sp.resultant(minors[0],q,V) for q in minors[1:]]
    Pu=sp.Poly(sp.gcd(*resultants),U,domain=sp.QQ).monic()
    assert Pu.degree()==51 and Pu.is_irreducible

    # Work over Q[U]/(Pu). A common root of the remainders in V
    # determines its powers uniquely: a nonzero positive-power
    # minor is established by reduction at a simple root mod 1019.
    from flint import nmod_mat
    prime,uu,vv,zz=1019,215,834,528
    def red(v):
        v=sp.Rational(v)
        return int(v.p)*pow(int(v.q),-1,prime)%prime
    assert all(int(v.q)%prime for v in Pu.all_coeffs())
    assert all(int(v.q)%prime for q in minors
               for v in sp.Poly(q,U,V,domain=sp.QQ).coeffs())
    assert all(int(v.q)%prime for q in eq
               for v in sp.Poly(q.as_expr(),U,V,z,domain=sp.QQ).coeffs())
    assert red(Pu.eval(uu))==0
    assert red(Pu.diff().eval(uu))!=0
    assert int(forbidden.eval({U:uu,V:vv}))%prime
    degree=18
    rows=[]
    for q in minors:
        pol=sp.Poly(q,V)
        assert pol.degree()<=degree
        for k in range(degree-pol.degree()+1):
            rows.append([red(pol.nth(j-k).subs(U,uu))
                         if 0<=j-k<=pol.degree() else 0
                         for j in range(degree+1)])
    assert nmod_mat([row[1:] for row in rows],prime).rank()==degree
    assert all(sum(c*pow(vv,j,prime) for j,c in enumerate(row))%prime==0
               for row in rows)
    # This gives V uniquely in the number field. A coefficient of z
    # is a unit at the residue and hence is nonzero in that field.
    values=[(red(q.nth(0).subs({U:uu,V:vv})),
             red(q.nth(1).subs({U:uu,V:vv}))) for q in eq]
    assert any(b for a,b in values)
    assert all((a+b*zz)%prime==0 for a,b in values)

    # The three proper labels a,b,z determine a singular Jacobi
    # hull matrix. Its determinant is nonzero in the number field:
    # the computed residue of its value at the unique V,z is nonzero.
    hull=(X**2-U*X+V)*(X-z)
    cols=[column(f,hull) for f in (X*D6,D6,D5)]
    H=sp.Matrix.hstack(*cols).det()
    assert all(int(v.q)%prime for v in sp.Poly(H,U,V,z,domain=sp.QQ).coeffs())
    assert red(H.subs({U:uu,V:vv,z:zz}))==865
    print("Distinct-center one-pure split origin: degree-51 field excluded.")


def check_distinct_middle_literal_endpoints():
    """Exact exclusion of both literal endpoints in the nonpure distinct chart.

    The second primitives have no terminal-axis correction, so each
    scalar model belongs to one of fifteen one-parameter families.
    Use the genuine joint moments and the Jacobi-hull product
    divisibility, not a lift from finite-field infeasibility.
    """
    from itertools import product
    v,w,z,delta=sp.symbols("v w z delta")
    I=lambda f:primitive(sp.expand(f)).subs(X,1)
    Jstar=lambda f:primitive(sp.expand(f)).subs(X,1)-primitive(sp.expand(f))
    D=X*(X-1)
    D5,D6=[sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic().as_expr()
           for n in (5,6)]
    inv=sp.invert(D5,D6,X)
    moments={};hull={}
    for j,k in product(range(2,7),repeat=2):
        G=j*X**(j-1);H=k*(1-X)**(k-1)
        F=X**j;K=(1-X)**k
        moments[j,k]=[I(F*g) for g in (H,X*H,K,X**2*H,X*K,Jstar(X*H))]
        moments[j,k]+=[I(D*G*g) for g in (H,X*H,K)]
        L=sp.cancel((F-D6/D6.subs(X,1))/(X-1))
        R=sp.cancel((K-D6/D6.subs(X,0))/X)
        hull[j,k]=[]
        for f in (L*R,G*H):
            rem=sp.rem(sp.expand(f*inv),D6,X)
            quo,err=sp.div(sp.expand(f-D5*rem),D6,X)
            assert err==0
            hull[j,k].append(([sp.Poly(rem,X).nth(i) for i in range(6)],
                               [sp.Poly(quo,X).nth(i) for i in range(5)]))

    def models(t):
        out={}
        for m in range(2,7):
            for N in range(m,7):
                cs={m:sp.S.One}
                for j in range(m+1,N+1):
                    cs[j]=sp.expand(cs[j-1]*(j-1-N+t*(
                        sp.Rational(1,N+1)-sp.Rational(1,j)))/(j-m))
                out[m,N]=cs
        return out

    def unit(G):
        return len(G.polys)==1 and G.polys[0].as_expr()==1

    A,B=models(v),models(w)
    remaining=0
    for left,right in product(A,B):
        f,g=A[left],B[right]
        eq=[sp.Poly(sp.expand(sum(c*b*moments[j,k][i]
              for j,c in f.items() for k,b in g.items())),v,w,
              domain=sp.QQ).clear_denoms()[1].as_expr() for i in range(9)]
        eq=[e for e in eq if e]
        if any(e.is_number for e in eq):continue
        # Nonzero leading coefficients, and nonzero reciprocal of a
        # when the family is not monomial.
        lead=f[left[1]]*g[right[1]]
        if left[0]<left[1]:lead*=v
        if right[0]<right[1]:lead*=w
        G=sp.groebner(eq+[1-z*lead],z,v,w,domain=sp.QQ,order="grevlex")
        if unit(G):continue
        remaining+=1

        # Let P=L R-delta G H. If P is a Jacobi hull times a
        # cubic or lower polynomial, W = D5^{-1} P mod D6
        # has degree <=3, and Z=(P-D5 W)/D6 is an affine multiple
        # of W. These necessary equations also allow delta=0.
        def reduced(q,i):
            a=sum(c*b*hull[j,k][0][q][i] for j,c in f.items() for k,b in g.items())
            b=-sum(c*d*hull[j,k][1][q][i] for j,c in f.items() for k,d in g.items())
            return G.reduce(sp.expand(a))[1]+delta*G.reduce(sp.expand(b))[1]
        W=[reduced(0,i) for i in range(6)]
        Z=[reduced(1,i) for i in range(5)]
        extra=[W[4],W[5]]
        M=sp.Matrix([[W[i] if i<4 else 0,W[i-1] if i>=1 else 0,Z[i]]
                     for i in range(5)])
        for inds in combinations(range(5),3):
            q=sp.Poly(M[list(inds),:].det(),delta)
            extra.append(sp.expand(sum(G.reduce(c)[1]*delta**j
                                      for (j,),c in q.terms())))
        extra=[e for e in extra if e]
        if any(e.is_number for e in extra):continue
        assert unit(sp.groebner([*G.exprs,*extra],z,delta,v,w,
                                domain=sp.QQ,order="grevlex"))
    assert remaining==38
    print("Distinct literal endpoints: 225 model-family pairs, 38 joint-moment"
          " survivors, all excluded by exact Jacobi-hull minors.")


def distinct_middle_joint_moment_matrix(F):
    """Six scalar pairings against H=(X-1) times a quartic."""
    I=lambda f:primitive(sp.expand(f)).subs(X,1)
    Js=lambda f:I(f)-primitive(sp.expand(f))
    cols=[]
    for j in range(5):
        H=(X-1)*X**j;K=Js(H)
        cols.append([I(F*v) for v in
                     (H,X*H,K,X**2*H,X*K,Js(X*H))])
    return sp.Matrix(cols).T


def bihomogeneous_binary_rank(polys,vs,prime,lgrade,rgrade):
    """Rank of monomial multiples of equations in two binary pairs."""
    from flint import nmod_mat
    cols=[u+v for u in homogeneous_monomials(2,lgrade)
              for v in homogeneous_monomials(2,rgrade)]
    index={v:i for i,v in enumerate(cols)}
    rows=[]
    for f in polys:
        q=sp.Poly(f,*vs,modulus=prime)
        if q.is_zero:continue
        terms=q.terms()
        i,j=sum(terms[0][0][:2]),sum(terms[0][0][2:])
        assert all(sum(t[:2])==i and sum(t[2:])==j for t,c in terms)
        for u in homogeneous_monomials(2,lgrade-i):
            for v in homogeneous_monomials(2,rgrade-j):
                r=[0]*len(cols)
                for t,c in terms:
                    r[index[tuple(x+z for x,z in zip(t,u+v))]]=int(c)%prime
                rows.append(r)
    return nmod_mat(rows,prime).rank()


def single_literal_hull(P,D5,D6):
    """Necessary remainder and bordered matrix for the single-literal hull."""
    W=sp.rem(sp.expand(sp.invert(D5,D6,X)*P),D6,X)
    Y,err=sp.div(sp.expand(P-D5*W),D6,X)
    assert err==0
    assert sp.Poly(Y,X).degree()<=5
    WC=[sp.Poly(W,X).nth(i) for i in range(6)]
    YC=[sp.Poly(Y,X).nth(i) for i in range(6)]
    N=sp.Matrix([[WC[i],WC[i-1] if i else 0,YC[i]] for i in range(6)])
    return [WC[5],sum(WC)],N


def single_literal_residue_rank(P_y,y,yy,prime,vs,eq,N,lgrade,rgrade):
    """A good residue full-rank minor is nonzero in the quintic field."""
    assert P_y.degree()==5 and P_y.is_irreducible
    def red(v):
        v=sp.Rational(v)
        assert int(v.q)%prime
        return int(v.p)*pow(int(v.q),-1,prime)%prime
    assert yy not in (0,1)
    assert sp.Poly.from_list([red(v) for v in P_y.all_coeffs()],
                             y,modulus=prime).eval(yy)==0
    def modpoly(f):
        out={}
        for (j,*t),c in sp.Poly(f,y,*vs,domain=sp.QQ).terms():
            t=tuple(t)
            out[t]=(out.get(t,0)+red(c)*pow(yy,j,prime))%prime
        return sp.Poly.from_dict(out,vs,modulus=prime).as_expr()
    equations=[modpoly(q) for q in eq]
    N=N.applyfunc(modpoly)
    equations.extend(sp.Poly(N[list(inds),:].det(),*vs,
                             modulus=prime).as_expr()
                     for inds in combinations(range(6),3))
    return bihomogeneous_binary_rank(equations,vs,prime,lgrade,rgrade)


def check_distinct_middle_single_literal_monomial():
    """Number-field rank certificate for F = X^m at a literal zero center."""
    y,a,b,d,e=sp.symbols("y a b d e")
    vs=(a,b,d,e)
    D5,D6=[sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic().as_expr()
           for n in (5,6)]
    I=lambda f:primitive(sp.expand(f)).subs(X,1)
    Js=lambda f:I(f)-primitive(sp.expand(f))

    def project(f):
        return sp.Matrix([sp.Poly(sp.rem(sp.expand(f),D6,X),X).nth(i)
                          for i in range(6)])

    residues=((1009,256),(1013,201),(1009,180),(1009,584),(1009,172))
    for m,(prime,yy) in zip(range(2,7),residues):
        F=X**m;G=sp.diff(F,X)
        # Exact rational kernel of the six forward scalar moments.
        B=distinct_middle_joint_moment_matrix(F).nullspace()
        assert len(B)==2
        H=sum((a*B[0][i]+b*B[1][i])*(X-1)*X**i for i in range(5))
        K=Js(H)
        # Reflected second-primitive compatibility modulo D6.
        h=sp.cancel(H.subs(X,1-X)/X)
        f=primitive(X*h)
        M=sp.Matrix.hstack(project((X-1)*(X-1+y)*h),
                           project(f/X),project(f),project(primitive(f)/X))
        eq=[sp.expand(M[list(inds),:].det(method="domain-ge"))
            for inds in combinations(range(6),4)]
        P_y=sp.Poly(sp.cancel((D6.subs(X,y)-D6.subs(X,1)*y**m)/(y-1)),
                    y,domain=sp.QQ)
        assert P_y.degree()==5 and P_y.is_irreducible

        # P is homogenized in (d,e); actual values are (1,delta).
        R=sp.cancel((K-K.subs(X,0)*D6/D6.subs(X,0))/X)
        P=sp.expand(d*(F-D6/D6.subs(X,1))*R-e*(X-y)*G*H)
        hull,N=single_literal_hull(P,D5,D6)
        assert single_literal_residue_rank(P_y,y,yy,prime,vs,
                                           eq+hull,N,4,3)==20
        print(f"Single literal center monomial m={m}: irreducible quintic, "
              f"residue ({prime},{yy}), bidegree (4,3) rank 20/20.")


def check_distinct_middle_single_literal_short_models():
    """Exclude the gap-one and gap-two nonmonomial forward models."""
    y,a,b,d,e,t,delta=sp.symbols("y a b d e t delta")
    D5,D6=[sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic().as_expr()
           for n in (5,6)]
    I=lambda f:primitive(sp.expand(f)).subs(X,1)
    Js=lambda f:I(f)-primitive(sp.expand(f))
    # The middle coefficient of the gap-two model is nonzero by
    # the recurrence and its nonzero highest coefficient.
    for m in range(2,5):
        F=X**m*(a+b*X+t*X**2)
        J=primitive(F)
        M=sp.Matrix([[sp.Poly(q,X).nth(i) for i in range(m,m+5)]
                      for q in (F,X*F,X**2*F,X*J,primitive(X*F))])
        assert sp.cancel(M.det()/(a**3*b*t)).is_Rational
        assert M.det()!=0
        gram=sp.Matrix([[I(X**(m+i+j)*(X-1)) for j in range(5)]
                        for i in range(5)])
        assert gram.det()!=0
        print(f"Single literal center gap two m={m}: full five-moment rank.")

    residues=((1009,101),(1009,561),(1009,857),(1013,170))
    for m,(prime,yy) in zip(range(2,6),residues):
        B=sp.Matrix([[I(X**k*(X-1)*X**j) for j in range(5)]
                     for k in range(m,m+4)]).nullspace()
        assert len(B)==1
        H=sum(B[0][i]*(X-1)*X**i for i in range(5))
        K=Js(H)
        assert K.subs(X,0)!=0
        R=sp.cancel((K-K.subs(X,0)*D6/D6.subs(X,0))/X)
        # If the y-partner is on the right, R(y)=0.
        P_y=sp.Poly(R.subs(X,y),y,domain=sp.QQ)
        assert P_y.degree()==5 and P_y.is_irreducible
        F=a*X**m+b*X**(m+1)
        P=d*(F-F.subs(X,1)*D6/D6.subs(X,1))*R-e*(X-y)*sp.diff(F,X)*H
        hull,N=single_literal_hull(P,D5,D6)
        assert single_literal_residue_rank(P_y,y,yy,prime,(a,b,d,e),
                                           hull,N,4,4)==25

        # If the y-partner is on the left, the forward correction
        # vanishes at y. Its two nonzero coefficients are fixed up
        # to scale by this relation (y != 0,1).
        D=D6.subs(X,y)/D6.subs(X,1)
        A=sp.cancel((y**(m+1)-D)/(y-1))
        B=sp.cancel((D-y**m)/(y-1))
        F=A*X**m+B*X**(m+1)
        P=(F-F.subs(X,1)*D6/D6.subs(X,1))*R-delta*(X-y)*sp.diff(F,X)*H
        hull,N=single_literal_hull(P,D5,D6)
        eq=hull+[sp.expand(N[list(inds),:].det())
                 for inds in combinations(range(6),3)]
        sat=sp.Poly(y*(y-1)*A*B*delta,y,delta,domain=sp.QQ)
        def strip(f):
            p=sp.Poly(f,y,delta,domain=sp.QQ)
            while not p.is_zero:
                g=sp.gcd(p,sat)
                if g.total_degree()==0:break
                p=p.exquo(g)
            return p.as_expr()
        eq=[strip(q) for q in eq if q]
        # Common finite delta implies every pairwise resultant is
        # zero, even under a leading-coefficient drop.
        g=None
        used=0
        for i,j in combinations(range(len(eq)),2):
            r=sp.resultant(eq[i],eq[j],delta)
            if r==0:continue
            r=sp.Poly(strip(r),y,domain=sp.QQ)
            g=r if g is None else sp.gcd(g,r)
            used+=1
            if g.degree()==0:break
        assert g is not None and g.degree()==0
        print(f"Single literal center gap one m={m}: right-partner field "
              f"rank 25/25, left-partner resultant gcd 1 ({used} resultants).")

def check_distinct_middle_single_literal_long_models():
    """The three remaining nonmonomial families, using finite field ranks
    in finite-dimensional number-field algebras, not finite-point tests.
    """
    from flint import (fmpq, fmpq_mpoly_ctx, nmod_mpoly_ctx, nmod_poly,
                       nmod_mat)
    from itertools import product

    u,v=sp.symbols("u v")  # u=1/(a*y), v=1/y in the primitive recurrence.
    Q=fmpq_mpoly_ctx.get(("u","v"),"lex")
    def fl(f):
        p=sp.Poly(f,u,v,domain=sp.QQ)
        return Q.from_dict({t:fmpq(int(c.p),int(c.q)) for t,c in p.terms()})
    def sy(f):
        return sum(sp.Rational(int(c.numerator),int(c.denominator))
                   *u**t[0]*v**t[1] for t,c in f.to_dict().items())
    D5,D6=[sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic().as_expr()
           for n in (5,6)]
    I=lambda f:primitive(sp.expand(f)).subs(X,1)
    Js=lambda f:I(f)-primitive(sp.expand(f))
    def at_y(f):
        return sp.cancel(v**6*f.subs(X,1/v))

    # The scalar hull is linear in each of the model coefficients.
    # Precompute its rational coefficient maps, using vP to clear 1/v.
    maps={}
    for j,k in product(range(2,7),range(5)):
        F=X**j;H=(X-1)*X**k;K=Js(H)
        R=sp.cancel((K-K.subs(X,0)*D6/D6.subs(X,0))/X)
        for mode,P in (
            ("d",v*(F-F.subs(X,1)*D6/D6.subs(X,1))*R),
            ("e",-(v*X-1)*sp.diff(F,X)*H),
            ("d0",v*F*R),("f0",-v*D6*R)
        ):
            W=sp.rem(sp.expand(sp.invert(D5,D6,X)*P),D6,X)
            Y,err=sp.div(sp.expand(P-D5*W),D6,X)
            assert err==0 and sp.Poly(Y,X).degree()<=5
            maps[j,k,mode]=[[sp.Poly(Z,X).nth(i) for i in range(6)]
                           for Z in (W,Y)]

    def strip(f,sat):
        p=sp.Poly(f,u,v,domain=sp.QQ)
        assert not p.is_zero
        while True:
            g=sp.gcd(p,sat)
            if g.total_degree()==0:return p.monic()
            p=p.exquo(g)

    def factor_v(res):
        """Drop only the already excluded v=0,1 factors."""
        out=[]
        for fac,_ in res.factor()[1]:
            q=sp.Poly(sy(fac),v,domain=sp.QQ).monic()
            if q.degree()==1 and (q.eval(0)==0 or q.eval(1)==0):continue
            assert q.is_irreducible
            out.append(q)
        assert len(out)==1
        return out[0]

    def residue_certificate(g,fac,pol,F,cof,mode,prime,vv):
        """Full span modulo the partner equation and monic curve.

        The original algebra is K[u]/g for K=QQ[v]/fac. At a
        good residue its quotient by pol is GF(prime)[u]/gcd.
        Full coefficient span in that quotient proves full span
        in the original finite algebra after adjoining pol.
        """
        n=3 if mode=="zero" else 2
        ctx=nmod_mpoly_ctx.get(tuple(["u","d","e","f"][:n+1]),prime,"lex")
        gens=ctx.gens();uu,d,e=gens[:3]
        def red(q):
            q=sp.Rational(q)
            assert int(q.q)%prime
            return int(q.p)*pow(int(q.q),-1,prime)%prime
        def spec(f):
            p=sp.Poly(f,u,v,domain=sp.QQ)
            out={}
            for (i,j),c in p.terms():
                t=(i,)+(0,)*n
                out[t]=(out.get(t,0)+red(c)*pow(vv,j,prime))%prime
            return ctx.from_dict(out)
        assert vv not in (0,1)
        FF=nmod_poly([red(fac.nth(i)) for i in range(fac.degree()+1)],prime)
        assert FF.degree()==fac.degree() and FF(vv)==0
        def univariate(p):
            return nmod_poly([int(p.to_dict().get((i,)+(0,)*n,0))
                              for i in range(p.total_degree()+1)],prime)
        g0=univariate(spec(g.as_expr()))
        assert g0.degree()==g.degree(u)
        assert g0.leading_coefficient()==1
        gg=g0.gcd(univariate(spec(sy(pol))))
        assert gg.degree()==1
        # Partner multiplication has image of dimension deg(g)-deg(gg).
        # Its quotient is exactly the one-dimensional residue algebra.
        mod=ctx.from_dict({(i,)+(0,)*n:int(gg[i])
                           for i in range(gg.degree()+1)})
        cs=[spec(q.as_expr())%mod for q in cof]
        fs=[spec(sp.Poly(F,X).nth(j))%mod for j in range(2,7)]
        W=[ctx.constant(0) for _ in range(6)];Y=W.copy()
        for j,k in product(range(2,7),range(5)):
            c=fs[j-2]*cs[k]%mod
            for typ,tag in (("d0" if n==3 else "d",d),("e",e)):
                ww,yy=maps[j,k,typ]
                for i in range(6):
                    W[i]+=c*tag*spec(ww[i])
                    Y[i]+=c*tag*spec(yy[i])
        if n==3:
            f=gens[3]
            for k in range(5):
                ww,yy=maps[2,k,"f0"]
                for i in range(6):
                    W[i]+=cs[k]*f*spec(ww[i])
                    Y[i]+=cs[k]*f*spec(yy[i])
        W=[w%mod for w in W];Y=[w%mod for w in Y]
        A=[[W[i],W[i-1] if i else ctx.constant(0),Y[i]] for i in range(6)]
        eq=[W[5],sum(W,ctx.constant(0))]
        if n==3:
            # K(0)=0 forces the left partner case (verified by the
            # resultant gcd below). The forward correction vanishes at y.
            eq.append((d*spec(at_y(F))-f*spec(at_y(D6)))%mod)
        for i,j,k in combinations(range(6),3):
            a,b,c=A[i];dd,ee,ff=A[j];h,l,o=A[k]
            eq.append((a*(ee*o-ff*l)-b*(dd*o-ff*h)+c*(dd*l-ee*h))%mod)
        grade=4
        mons=homogeneous_monomials(n,grade)
        index={a:i for i,a in enumerate(mons)}
        rows=[]
        for q in eq:
            if q.is_zero():continue
            terms=q.to_dict()
            degrees={sum(a[1:]) for a in terms}
            assert len(degrees)==1
            degree=degrees.pop()
            for h in homogeneous_monomials(n,grade-degree):
                r=[0]*len(mons)
                for a,c in terms.items():
                    assert a[0]==0
                    r[index[tuple(x+y for x,y in zip(a[1:],h))]]=int(c)%prime
                rows.append(r)
        assert nmod_mat(rows,prime).rank()==len(mons)
        return len(mons)

    # Each entry is (m,N), then left/right/zero residues and expected
    # degrees of the three univariate candidate polynomials.
    cases=(
        (2,5,((1019,965),(1021,355),(1009,493)),(34,35,10)),
        (3,6,((1009,763),(1009,80),(1009,991)),(34,35,10)),
        (2,6,((1009,807),(1021,867),(1009,861)),(73,70,20)),
    )
    for m,N,residues,degrees in cases:
        coeff={m:sp.S.One}
        for i in range(m+1,N+1):
            coeff[i]=sp.expand(coeff[i-1]*((i-1-N)*v
                   +u*(sp.Rational(1,N+1)-sp.Rational(1,i)))/(i-m))
        F=sum(c*X**i for i,c in coeff.items())
        sat=sp.Poly(coeff[N]*u*v*(v-1),u,v,domain=sp.QQ)
        M=distinct_middle_joint_moment_matrix(F)
        g=strip(M[:5,:].det(method="domain-ge"),sat)
        # Monic in u over QQ[v], so reduction gives a finite free algebra.
        assert sp.Poly(g.as_expr(),u).LC()==1
        assert g.degree(u)==(10 if N-m==4 else 5)
        GG=fl(g.as_expr())
        cofs=[];K0=[];KP=[]
        for inds in ((0,1,2,3),(0,1,2,4)):
            A=M[list(inds),:]
            cof=[sp.Poly((-1)**i*A[:,[j for j in range(5) if j!=i]]
                         .det(method="domain-ge"),u,v,domain=sp.QQ)
                 for i in range(5)]
            # Remove only factors known nonzero from the model guard.
            common=sp.Poly(sp.gcd_list([q.as_expr() for q in cof]),
                           u,v,domain=sp.QQ)
            guard=sp.gcd(common,sat)
            cof=[q.exquo(guard) for q in cof]
            cofs.append(cof)
            H=sum(cof[i].as_expr()*(X-1)*X**i for i in range(5))
            K=Js(H)
            K0.append(fl(K.subs(X,0))%GG)
            KP.append(fl(at_y(K-K.subs(X,0)*D6/D6.subs(X,0)))%GG)
        FP=fl(at_y(F-F.subs(X,1)*D6/D6.subs(X,1)))%GG
        resL=GG.resultant(FP,0)
        resR=GG.resultant(KP[0],0).gcd(GG.resultant(KP[1],0))
        resZ=GG.resultant(K0[0],0).gcd(GG.resultant(K0[1],0))
        # A zero K(0) and right partner would require both disjoint factors.
        facs=[factor_v(r) for r in (resL,resR,resZ)]
        assert tuple(f.degree() for f in facs)==degrees
        assert sp.gcd(facs[1],facs[2]).degree()==0
        for mode,fac,pol,(prime,vv) in zip(
                ("left","right","zero"),facs,(FP,KP[0],K0[0]),residues):
            rank=residue_certificate(g,fac,pol,F,cofs[0],mode,prime,vv)
            print(f"Single literal long model ({m},{N}), {mode}: "
                  f"degree {fac.degree()}, residue ({prime},{vv}), "
                  f"rank {rank}/{rank} in the partner quotient.")

def check_distinct_middle_both_proper_monomial():
    """Exclude proper distinct middle labels when either primitive is monomial."""
    from flint import nmod_mpoly_ctx,nmod_mat
    from itertools import product
    x,y,d,e=sp.symbols("x y d e")
    D5,D6=[sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic().as_expr()
           for n in (5,6)]
    inv=sp.invert(D5,D6,X)
    I=lambda f:primitive(sp.expand(f)).subs(X,1)
    def proper(f):
        p=sp.Poly(f,X,domain=sp.QQ).monic()
        for a in (0,1):
            while p.eval(a)==0:p=p.exquo(sp.Poly(X-a,X))
        return p
    prime=1009
    ctx=nmod_mpoly_ctx.get(("y","x","d","e"),prime,"lex")
    yy,xx,dd,ee=ctx.gens()
    def red(q):
        q=sp.Rational(q)
        assert int(q.q)%prime
        return int(q.p)*pow(int(q.q),-1,prime)%prime
    def spec(f):
        return ctx.from_dict({t:red(c) for t,c in
                              sp.Poly(f,y,x,d,e,domain=sp.QQ).terms()})
    for m in range(2,7):
        F=X**m;G=sp.diff(F,X)
        B=sp.Matrix([[I(X**k*(X-1)*X**j) for j in range(5)]
                     for k in range(m-1,m+3)]).nullspace()
        assert len(B)==1
        H=sum(B[0][i]*(X-1)*X**i for i in range(5))
        K=I(H)-primitive(sp.expand(H))
        assert K.subs(X,0)!=0
        for corr in (0,1):
            R=F-corr*D6/D6.subs(X,1)
            T=K-corr*K.subs(X,0)*D6/D6.subs(X,0)
            if corr:
                # No complete left or right pair; one middle partner
                # on each side. Name the left-partner label x.
                assert sp.gcd(T,H)==1
                p,q=proper(R),proper(T)
                px=p.as_expr().subs(X,x);qy=q.as_expr().subs(X,y)
                nx,ny=p.degree(),q.degree()
                assert (nx,ny)==(5,5)
            else:
                # Both proper middle partners on the right; distinct
                # roots of the same quartic after endpoint removal.
                p=proper(T);px=p.as_expr().subs(X,x)
                qy=sp.cancel((p.as_expr().subs(X,y)-px)/(y-x))
                nx,ny=p.degree(),p.degree()-1
                assert (nx,ny)==(4,3)
            assert sp.Poly(px,x).LC()==1 and sp.Poly(qy,y).LC()==1
            P=d*R*T-e*(X-x)*(X-y)*G*H
            W=sp.rem(sp.expand(inv*P),D6,X)
            Y,err=sp.div(sp.expand(P-D5*W),D6,X)
            assert err==0 and sp.Poly(Y,X).degree()<=6
            WC=[sp.Poly(W,X).nth(i) for i in range(7)]
            YC=[sp.Poly(Y,X).nth(i) for i in range(7)]
            gx,gy=spec(px),spec(qy)
            def mod(f):return f%gy%gx
            A=[[mod(spec(WC[i])),mod(spec(WC[i-1])) if i else ctx.constant(0),
                mod(spec(YC[i]))] for i in range(7)]
            eq=[mod(spec(sum(WC))),mod(spec(WC[0]))]
            for i,j,k in combinations(range(7),3):
                a,b,c=A[i];l,t,n=A[j];h,o,r=A[k]
                eq.append(mod(a*(t*r-n*o)-b*(l*r-n*h)+c*(l*o-t*h)))
            grade=4;width=nx*ny*(grade+1);rows=[]
            for z in eq:
                if z.is_zero():continue
                degs={i[2]+i[3] for i in z.to_dict()}
                assert len(degs)==1
                deg=degs.pop()
                for i,j in product(range(ny),range(nx)):
                    zz=mod(z*yy**i*xx**j)
                    for a in range(grade-deg+1):
                        row=[0]*width
                        for (iy,ix,id,ie),cc in zz.to_dict().items():
                            row[(iy*nx+ix)*(grade+1)+id+a]=int(cc)%prime
                        rows.append(row)
            assert nmod_mat(rows,prime).rank()==width
            print(f"Both proper monomial m={m}, correction {corr}: "
                  f"full degree-four finite-algebra rank {width}/{width}.")

def proper_primitive_pencil(F):
    """Six coefficient rows of the normalized scalar second-primitive identity."""
    G=sp.diff(F,X)
    D6=sp.Poly(sp.jacobi(6,1,1,2*X-1),X).monic().as_expr()
    polys=(-X*G,G-2*X*D6/D6.subs(X,0),F,X*F,-primitive(F),X**2*G)
    return sp.Matrix([[sp.Poly(q,X).nth(k) for q in polys] for k in range(2,8)])


def check_distinct_middle_both_proper_primitive_rank():
    """Exclude rank-deficient consistent second-primitive pencils."""
    from flint import fmpq,fmpq_mpoly_ctx
    a,b,c,d,L=sp.symbols("a b c d L")
    F=X**2+a*X**3+b*X**4+c*X**5+d*X**6
    A=proper_primitive_pencil(F)
    i,j=[0,1,5],[2,3,4]
    B=A[i,[2,3,4]]
    assert B.det()==4*d/21
    T=(A[j,[0,1,5]]-A[j,[2,3,4]]*B.inv()*A[i,[0,1,5]]).applyfunc(
        lambda q:sp.factor(d*q))
    assert T[:,0]==sp.Matrix([d*(9*a**2-32*b)/16,
                             3*d*(a*b-10*c)/10,d*(a*c-32*d)/8])
    assert T[:,2]==sp.Matrix([-3*a*d/4,-4*b*d/5,-c*d/2])
    # If a=0, rank <=1 of the augmented projection first forces
    # b=c=0, then contradicts the two nonzero entries in distinct columns.
    assert T[0,1].subs({a:0,b:0,c:0})==1650*d
    assert T[2,0].subs({a:0,b:0,c:0})==-4*d*d
    # Otherwise rank <=1 makes the S column L times the constant column.
    BB=a*(9*a+12*L)/32
    CC=BB*(3*a+8*L)/30
    DD=CC*(a+4*L)/32
    Q=fmpq_mpoly_ctx.get(("a","L"),"lex")
    def fl(f):
        p=sp.Poly(f,a,L,domain=sp.QQ)
        return Q.from_dict({t:fmpq(int(q.p),int(q.q)) for t,q in p.terms()})
    def sy(f):
        return sum(sp.Rational(int(q.numerator),int(q.denominator))
                   *a**t[0]*L**t[1] for t,q in f.to_dict().items())
    cols=[fl(T[k,1].subs({b:BB,c:CC,d:DD},simultaneous=True)) for k in range(3)]
    aa,ll=Q.gens()
    b0,c0,d0=map(fl,(BB,CC,DD))
    # Divide out only the known nonzero a,b,c,d factors.
    sat=aa*b0*c0*d0
    def strip(f):
        while True:
            g=f.gcd(sat)
            if g.is_constant():return f
            f=f/g
    E1=strip(cols[0]*(-4*b0/5)-cols[1]*(-3*aa/4))
    E2=strip(cols[0]*(-c0/2)-cols[2]*(-3*aa/4))
    res=E1.resultant(E2,"L")
    expected={sp.Rational(-28,3),sp.Rational(-32,3),sp.Rational(-12),
              sp.Rational(-40,3),sp.Rational(-44,3)}
    roots=set()
    for f,_ in res.factor()[1]:
        q=sp.Poly(sy(f),a,domain=sp.QQ)
        assert q.degree()==1
        val=-q.nth(0)/q.nth(1)
        if val!=0:roots.add(val)
    assert roots==expected
    I=lambda f:primitive(sp.expand(f)).subs(X,1)
    Js=lambda f:I(f)-primitive(sp.expand(f))
    for val in sorted(roots):
        g=sp.gcd(sp.Poly(sy(E1).subs(a,val),L,domain=sp.QQ),
                 sp.Poly(sy(E2).subs(a,val),L,domain=sp.QQ)).monic()
        assert g.as_expr()==L+1
        f=F.subs({b:BB,c:CC,d:DD},simultaneous=True).subs({a:val,L:-1})
        M=distinct_middle_joint_moment_matrix(f)
        H=[sum(t[j]*(X-1)*X**j for j in range(5)) for t in M.nullspace()]
        assert H
        # A nonmonomial opposite primitive in the proper chart
        # requires degree five H and a simple zero at one.
        assert (all(sp.Poly(h,X).degree()<5 for h in H) or
                all(sp.diff(h,X).subs(X,1)==0 for h in H))
    print("Both-proper rank-deficient primitive pencil: five rational "
          "exceptional models, all excluded by six scalar moments.")


def check_distinct_middle_both_proper_moment_rank():
    """The six scalar moments have rank four in the remaining chart."""
    from flint import fmpq,fmpq_mpoly_ctx
    from itertools import permutations
    z,a,b,c,d=sp.symbols("z a b c d")
    F=X**2+a*X**3+b*X**4+c*X**5+d*X**6
    M=distinct_middle_joint_moment_matrix(F)
    # The rank-at-most-four moment variety itself is a surface.
    # Its ideal already implies compatibility of the primitive pencil.
    eq5=[M[list(i),:].det(method="domain-ge") for i in combinations(range(6),5)]
    B=sp.groebner(eq5+[1-z*d],z,a,b,c,d,domain=sp.QQ,order="grevlex")
    assert B.reduce(proper_primitive_pencil(F).det(method="domain-ge"))[1]==0
    supports=[{i for i,e in enumerate(p.LM(order=B.order).exponents) if e}
              for p in B.polys]
    dimension=max(len(i) for j in range(6) for i in combinations(range(5),j)
                  if all(not t.issubset(i) for t in supports))
    assert dimension==2
    print("Normalized six-moment model variety: dimension two, "
          "primitive compatibility determinant belongs to its ideal.")
    Q=fmpq_mpoly_ctx.get(("a","b","c","d"),"lex")
    def fl(f):
        p=sp.Poly(f,a,b,c,d,domain=sp.QQ)
        return Q.from_dict({t:fmpq(int(q.p),int(q.q)) for t,q in p.terms()})
    def sy(f):
        return sum(sp.Rational(int(q.numerator),int(q.denominator))
                   *a**t[0]*b**t[1]*c**t[2]*d**t[3]
                   for t,q in f.to_dict().items())
    M=[[fl(x) for x in row] for row in M.tolist()]
    eq=[]
    for i in combinations(range(6),4):
        for j in combinations(range(5),4):
            p=Q.constant(0)
            for perm in permutations(j):
                term=Q.constant(1)
                for k,l in zip(i,perm):term*=M[k][l]
                p+=(-1)**sum(perm[k]>perm[l] for k in range(4)
                             for l in range(k+1,4))*term
            if not p.is_zero():eq.append(sy(p/p.leading_coefficient()))
    G=sp.groebner(eq+[1-z*d],z,a,b,c,d,domain=sp.QQ,order="grevlex")
    assert G.is_zero_dimensional
    L=G.fglm("lex")
    assert len(L.polys)==5
    q=sp.Poly(L.exprs[-1],d,domain=sp.QQ)
    assert q.degree()==10
    roots=sp.roots(q.as_expr(),d)
    assert roots=={sp.Rational(22):1,sp.Rational(33):2,
                   sp.Rational(143,3):3,sp.Rational(1001,15):4}
    expected={(-sp.Rational(32,3),36,-48,22),
              (-12,45,-66,33),(-sp.Rational(40,3),55,-88,sp.Rational(143,3)),
              (-sp.Rational(44,3),66,-sp.Rational(572,5),sp.Rational(1001,15))}
    found=set()
    for val in roots:
        sol={}
        for v,p in zip((z,a,b,c),L.exprs[:-1]):
            assert p.free_symbols<={v,d}
            assert sp.Poly(p,v).degree()==1 and sp.Poly(p,v).LC()==1
            sol[v]=-p.subs({v:0,d:val})
        found.add((sol[a],sol[b],sol[c],val))
    assert found==expected
    # These four normalized F are already excluded by the exact
    # exceptional primitive-pencils check; verify the moment reason too.
    for (aa,bb,cc,dd) in found:
        H=[sum(t[j]*(X-1)*X**j for j in range(5))
           for t in distinct_middle_joint_moment_matrix(
                       F.subs({a:aa,b:bb,c:cc,d:dd})).nullspace()]
        assert H
        assert (all(sp.Poly(h,X).degree()<5 for h in H) or
                all(sp.diff(h,X).subs(X,1)==0 for h in H))
    print("Both-proper moment rank below four: four rational exceptional "
          "models, all excluded by simple-root or degree requirement.")

def proper_scalar_hull_rank_mod(Ps,D5,D6,D,prime):
    """Homogeneous hull equations for a scalar-linear polynomial P.

    Include D|P as required by the two actual middle partners.
    """
    from flint import nmod_mpoly_ctx,nmod_mat
    n=len(Ps)
    ctx=nmod_mpoly_ctx.get(tuple("t%d"%i for i in range(n)),prime,"lex")
    vs=ctx.gens()
    gcd,inv,_=D5.xgcd(D6)
    assert gcd.degree()==0 and int(gcd[0])==1
    W=[ctx.constant(0) for _ in range(7)]
    Y=W.copy();R=[ctx.constant(0),ctx.constant(0)]
    for f,t in zip(Ps,vs):
        w=inv*f%D6
        y,err=divmod(f-D5*w,D6)
        assert not err and y.degree()<=6
        rr=f%D
        for i in range(7):
            if i<=w.degree():W[i]+=int(w[i])*t
            if i<=y.degree():Y[i]+=int(y[i])*t
        for i in range(2):
            if i<=rr.degree():R[i]+=int(rr[i])*t
    A=[[W[i],W[i-1] if i else ctx.constant(0),Y[i]] for i in range(7)]
    eq=[sum(W,ctx.constant(0)),W[0]]+R
    for i,j,k in combinations(range(7),3):
        a,b,c=A[i];d,e,f=A[j];h,l,o=A[k]
        eq.append(a*(e*o-f*l)-b*(d*o-f*h)+c*(d*l-e*h))
    grade=4;mons=homogeneous_monomials(n,grade)
    idx={a:i for i,a in enumerate(mons)}
    rows=[]
    for p in eq:
        if p.is_zero():continue
        terms=p.to_dict();degree=sum(next(iter(terms)))
        assert all(sum(t)==degree for t in terms)
        for e in homogeneous_monomials(n,grade-degree):
            r=[0]*len(mons)
            for t,c in terms.items():
                r[idx[tuple(x+y for x,y in zip(t,e))]]=int(c)
            rows.append(r)
    return nmod_mat(rows,prime).rank(),len(mons)


def check_proper_hull_endpoint_functionals():
    """The Jacobi remainder endpoint reads are ordinary scalar moments."""
    D5=sp.Poly(sp.jacobi(5,1,1,2*X-1),X).monic()
    D6=sp.Poly(sp.jacobi(6,1,1,2*X-1),X).monic()
    inv=sp.invert(D5,D6)
    # Both maps are linear on the degree-at-most-12 polynomial space.
    for i in range(13):
        W=(inv*sp.Poly(X**i,X)).rem(D6)
        assert W.eval(0)==396*int(i==0)-sp.Rational(22176,(i+1)*(i+2))
        assert W.eval(1)==sp.Rational(22176,i+2)-396
    print("Jacobi remainder endpoint functionals: thirteen exact scalar moment identities.")


def proper_scalar_hull_from_middle_mod(D5,D6,D,prime):
    """Proper Jacobi hull numerator determined by two distinct middle labels."""
    from flint import nmod_poly
    X=nmod_poly([0,1],prime)
    a,b,c=D6%D,D5%D,(X*D6)%D
    de=(int(a[0])*int(b[1])-int(a[1])*int(b[0]))%prime
    if not de:return None
    tn=(int(c[0])*int(b[1])-int(c[1])*int(b[0]))%prime
    kn=(int(a[0])*int(c[1])-int(a[1])*int(c[0]))%prime
    proper=de*X*D6-tn*D6-kn*D5
    assert proper%D==0
    return proper


def proper_scalar_fixed_hull_rank_mod(Ps,D5,D6,D,prime):
    """Linear rank test on the full hull determined by the middle labels."""
    from flint import nmod_poly,nmod_mat
    X=nmod_poly([0,1],prime)
    proper=proper_scalar_hull_from_middle_mod(D5,D6,D,prime)
    if proper is None:return None
    hull=X*(X-1)*proper
    rem=[f%hull for f in Ps]
    return nmod_mat([[int(f[i]) if i<=f.degree() else 0 for f in rem]
                     for i in range(hull.degree())],prime).rank()


def proper_scalar_one_middle_hull_rank_mod(Ps,D5,D6,clock,prime):
    """Four-column linear obstruction using only one proper middle clock.

    Requires the scalar-moment endpoint conditions and a zero of both
    polynomial columns at the selected actual middle clock.
    """
    from flint import nmod_poly,nmod_mat
    X=nmod_poly([0,1],prime);endpoint=X*(X-1)
    g,inv,_=D5.xgcd(D6)
    assert g.degree()==0 and int(g[0])==1
    W=[];Z=[]
    for P in Ps:
        w=inv*P%D6;y,err=divmod(P-D5*w,D6)
        assert not err
        z,err=divmod(int(D6(clock))*y+int(D5(clock))*w,X-clock)
        if err:return None
        w,errw=divmod(w,endpoint);z,errz=divmod(z,endpoint)
        if errw or errz:return None
        W.append(w);Z.append(z)
    cols=W+Z
    assert all(f.degree()<=3 for f in cols)
    return nmod_mat([[int(f[i]) if i<=f.degree() else 0 for f in cols]
                     for i in range(4)],prime).rank()


def proper_scalar_split_pencil_mod(F,D,D5,D6,clock,anchor,prime):
    """Coefficient matrix of the two linear quotient polynomials."""
    from flint import nmod_poly,nmod_mat
    X=nmod_poly([0,1],prime)
    f,errf=divmod(F,(X-anchor)*(X-clock))
    # K is the integral from X to 1, so its derivative is -H.
    G=F.derivative() if anchor==0 else -F.derivative()
    g,errg=divmod(G,X-anchor)
    if errf or errg:return None
    cols=[((P%D6)%D5) for P in (D*f,X*D*f,-D*g,-X*D*g)]
    return nmod_mat([[int(c[i]) if i<=c.degree() else 0 for c in cols]
                     for i in range(5)],prime)


def proper_scalar_left_split_rank_mod(F,D,D5,D6,clock,prime):
    """Project the left scalar zero-read determinant onto the Jacobi quotient."""
    M=proper_scalar_split_pencil_mod(F,D,D5,D6,clock,0,prime)
    return None if M is None else M.rank()


def proper_scalar_split_kernel_match_mod(F,K,D,D5,D6,x,y,prime):
    """Necessary left/right projective coefficient matching in the five-split case.

    A deficient rank at a residue is not by itself an exact exclusion.
    Return the two ranks and, when both equal 3, the two cross products
    between opposite coefficient blocks.
    """
    L=proper_scalar_split_pencil_mod(F,D,D5,D6,x,0,prime)
    R=proper_scalar_split_pencil_mod(K,D,D5,D6,y,1,prime)
    if L is None or R is None:return None
    ranks=L.rank(),R.rank()
    if ranks!=(3,3):return ranks,None
    U,du=L.nullspace();V,dv=R.nullspace()
    assert du==dv==1
    u=[int(U[i,0]) for i in range(4)]
    v=[int(V[i,0]) for i in range(4)]
    if not all((any(u[:2]),any(u[2:]),any(v[:2]),any(v[2:]))):
        return ranks,None
    return ranks,((u[0]*v[3]-u[1]*v[2])%prime,
                  (u[2]*v[1]-u[3]*v[0])%prime)




def proper_scalar_split_fifth_rank_mod(F,G,H,D,D5,D6,x,prime):
    """Compare GH and the recovered cubic product on the proper split labels."""
    from flint import nmod_poly,nmod_mat
    X=nmod_poly([0,1],prime)
    L=proper_scalar_split_pencil_mod(F,D,D5,D6,x,0,prime)
    proper=proper_scalar_hull_from_middle_mod(D5,D6,D,prime)
    if L is None or L.rank()!=3 or proper is None:return None
    U,n=L.nullspace()
    assert n==1
    p=nmod_poly([int(U[i,0]) for i in range(2)],prime)
    s=nmod_poly([int(U[i,0]) for i in range(2,4)],prime)
    Q,e=divmod(proper,D)
    g,eg=divmod(G,X);h,eh=divmod(H,X-1)
    if e or eg or eh or Q.degree()!=5 or not p or not s:return None
    A,B=(g*h)%Q,(D6*p*s)%Q
    return nmod_mat([[int(A[i]),int(B[i])] for i in range(5)],prime).rank()

def proper_scalar_center_from_split_mod(F,D5,D6,x,prime):
    """Recover kappa and second middle factor from one forward primitive.

    Return None at a bad residue or a deficient center pencil. A returned
    gcd of degree other than 1 violates the regular split condition only
    when the residue computation has been justified by an exact replay.
    """
    from flint import nmod_poly
    X=nmod_poly([0,1],prime)
    f,ef=divmod(F,X*(X-x));g,eg=divmod(F.derivative(),X)
    if ef or eg or f.degree()!=4 or g.degree()!=4:return None
    d,inv,_=f.xgcd(g)
    if d.degree()!=0 or not D6(x):return None
    inv*=pow(int(d[0]),-1,prime)
    B,e=divmod(int(D6(x))*D5-int(D5(x))*D6,X-x)
    assert not e
    a0=(inv*D6)%g;a1=(inv*B)%g
    ell0=int(a0[3]) if a0.degree()>=3 else 0
    ell1=int(a1[3]) if a1.degree()>=3 else 0
    if not ell1:return None
    ratio=ell0*pow(ell1,-1,prime)%prime
    a=a0-ratio*a1
    b,e=divmod(f*a-(D6-ratio*B),g)
    assert not e and a.degree()<=2 and b.degree()<=2
    return (ratio*int(D6(x))%prime,a.gcd(b))

def proper_scalar_good_residue(L,prime,dd,coefficients):
    """Recover the scalar model at a good residue of a triangular field basis."""
    from flint import nmod_mat,nmod_poly
    d=L.gens[-1]
    def red(v):
        v=sp.Rational(v)
        assert int(v.q)%prime
        return int(v.p)*pow(int(v.q),-1,prime)%prime
    def eval_univariate(q):
        p=sp.Poly(q,d,domain=sp.QQ)
        return nmod_poly([red(p.nth(i)) for i in range(p.degree()+1)],
                         prime)(dd)
    q=sp.Poly(L.exprs[-1],d,domain=sp.QQ)
    assert eval_univariate(q)==0
    vals=[]
    for v,expr in zip(L.gens[:-1],L.exprs[:-1]):
        assert expr.free_symbols<={v,d}
        p=sp.Poly(expr,v)
        assert p.degree()==1 and p.LC()==1
        vals.append(int(eval_univariate(-expr.subs(v,0))))
    assert vals[0]*dd%prime==1
    aa,bb,cc=coefficients(vals[1:],dd)
    return proper_scalar_from_coefficients(aa,bb,cc,dd,prime)


def proper_scalar_from_coefficients(aa,bb,cc,dd,prime):
    """Recover both scalar models from a normalized forward model residue."""
    from flint import nmod_mat,nmod_poly
    def red(v):
        v=sp.Rational(v)
        assert int(v.q)%prime
        return int(v.p)*pow(int(v.q),-1,prime)%prime
    a,b,c,d=sp.symbols("a b c d")
    F=X**2+a*X**3+b*X**4+c*X**5+d*X**6
    M=distinct_middle_joint_moment_matrix(F)

    # Evaluate the rational matrices coefficient by coefficient, so
    # all denominators used in the number-field residue map are units.
    def evaluate(f):
        out=0
        for t,v in sp.Poly(f,a,b,c,d,domain=sp.QQ).terms():
            term=red(v)
            for x,k in zip((aa,bb,cc,dd),t):
                term=term*pow(x,k,prime)%prime
            out=(out+term)%prime
        return out
    def mat(A):
        return nmod_mat([[evaluate(q) for q in row] for row in A.tolist()],prime)
    AM=mat(proper_primitive_pencil(F))
    ar,arank=AM.rref()
    assert arank==5 and all(int(ar[i,j])==(i==j)
                           for i in range(5) for j in range(5))
    S=-int(ar[0,5])%prime;P=-int(ar[1,5])%prime
    mr,mrank=mat(M).rref()
    assert mrank==4
    piv=[next(j for j in range(5) if mr[i,j]) for i in range(4)]
    k=next(j for j in range(5) if j not in piv)
    h=[0]*5;h[k]=1
    for i,j in enumerate(piv):h[j]=-int(mr[i,k])%prime
    xx=nmod_poly([0,1],prime)
    FF=nmod_poly([0,0,1,aa,bb,cc,dd],prime)
    GG=FF.derivative()
    H=(xx-1)*nmod_poly(h,prime)
    def J(f):
        return nmod_poly([0]+[int(f[i])*pow(i+1,-1,prime)%prime
                              for i in range(f.degree()+1)],prime)
    K=J(H)(1)-J(H)
    D=xx*xx-S*xx+P
    D5,D6=[sp.Poly(sp.jacobi(n,1,1,2*X-1),X).monic()
           for n in (5,6)]
    D5,D6=[nmod_poly([red(f.nth(i)) for i in range(f.degree()+1)],prime)
           for f in (D5,D6)]
    return FF,GG,H,K,D,D5,D6


def check_distinct_middle_both_proper_zero_endpoint_values():
    """Exclude simultaneous zero opposite endpoint values F(1)=K(0)=0."""
    from flint import nmod_mat,nmod_poly
    z,a,b,c,d=sp.symbols("z a b c d")
    F=X**2+a*X**3+b*X**4+c*X**5+d*X**6
    M=distinct_middle_joint_moment_matrix(F)
    I=lambda f:primitive(sp.expand(f)).subs(X,1)
    augmented=M.col_join(sp.Matrix([[I((X-1)*X**j) for j in range(5)]]))
    eq=[augmented[list(i),:].det(method="domain-ge")
        for i in combinations(range(7),5)]
    G=sp.groebner(eq+[1-z*d,F.subs(X,1)],z,a,b,c,d,
                  domain=sp.QQ,order="grevlex")
    assert G.is_zero_dimensional
    L=G.fglm("lex")
    assert len(L.polys)==5
    q=sp.Poly(L.exprs[-1],d,domain=sp.QQ)
    assert q.degree()==20 and q.is_irreducible
    prime,dd=1009,645
    FF,GG,H,K,D,D5,D6=proper_scalar_good_residue(L,prime,dd,lambda vals,d:vals)
    assert int(FF(1))==0 and int(K(0))==0
    # Endpoint constraints give alpha*beta=0. Each orientation leaves
    # a single arbitrary correction, plus the mixed-product coefficient.
    for correction in (-FF*D6,-D6*K):
        assert proper_scalar_hull_rank_mod(
            [FF*K,-D*GG*H,correction],D5,D6,D,prime)==(15,15)
    print("Both proper, F(1)=K(0)=0: irreducible degree 20, "
          "good residue (1009,645), both hull ranks 15/15.")


def check_distinct_middle_both_proper_single_zero_exceptional():
    """Three finite exceptional subcases when just F(1)=0."""
    z,a,b,d=sp.symbols("z a b d")
    F0=X**2+a*X**3+b*X**4+(-1-a-b-d)*X**5+d*X**6
    p=sp.cancel(F0/(X**2*(X-1)))
    prime=1009
    for case,degree,dd in (("double",15,767),("opposite_root",20,136),
                           ("proper_multiple",48,830)):
        if case=="double":
            F=X**2+a*X**3+(d-2*a-3)*X**4+(2+a-2*d)*X**5+d*X**6
            assert F.subs(X,1)==0 and sp.diff(F,X).subs(X,1)==0
            vars=(z,a,d)
        else:
            F=F0;vars=(z,a,b,d)
        M=distinct_middle_joint_moment_matrix(F)
        if case=="opposite_root":
            # H(0)=0 removes its constant quartic coordinate.
            M=M[:,1:]
        eq=[M[list(i),:].det(method="domain-ge")
            for i in combinations(range(6),M.cols)]
        if case=="proper_multiple":
            eq.append(sp.discriminant(p,X))
        G=sp.groebner(eq+[1-z*d],*vars,domain=sp.QQ,order="grevlex")
        assert G.is_zero_dimensional
        L=G.fglm("lex")
        assert len(L.polys)==len(vars)
        q=sp.Poly(L.exprs[-1],d,domain=sp.QQ)
        assert q.degree()==degree and q.is_irreducible
        def coefficients(vals,d):
            a=vals[0]
            if case=="double":
                return a,(d-2*a-3)%prime,(2+a-2*d)%prime
            b=vals[1]
            return a,b,(-1-a-b-d)%prime
        FF,GG,H,K,D,D5,D6=proper_scalar_good_residue(L,prime,dd,coefficients)
        assert int(FF(1))==0
        if case=="double":assert int(GG(1))==0
        if case=="opposite_root":assert int(H(0))==0
        # The simultaneous zero F(1)=K(0)=0 branch has already been
        # excluded. With F(1)=0 and K(0)!=0 the forward correction is zero.
        assert proper_scalar_hull_rank_mod(
            [FF*K,-D*GG*H,-FF*D6],D5,D6,D,prime)==(15,15)
        print(f"Both proper, single zero exceptional {case}: irreducible "
              f"degree {degree}, good residue ({prime},{dd}), hull rank 15/15.")

def exact_unit_ideal(equations,variables):
    """Exact rational unit-ideal check; use Singular if available."""
    import os,shutil,subprocess,tempfile
    singular=os.getenv("RK_SINGULAR") or shutil.which("Singular")
    if not singular:
        assert sp.groebner(equations,*variables,domain=sp.QQ,
                           order="grevlex").exprs==[1]
        return
    polynomials=[str(sp.Poly(f,*variables,domain=sp.QQ)
                     .clear_denoms()[1].as_expr()).replace("**","^")
                 for f in equations]
    script=("ring rr=0,("+",".join(map(str,variables))+"),dp;\n"
            "option(redSB);\nideal I="+",".join(polynomials)+";\n"
            'ideal G=std(I);\nif(size(G)==1 && G[1]==1){'
            'print("RK_EXACT_UNIT");};\nquit;\n')
    with tempfile.NamedTemporaryFile(mode="w",suffix=".sing") as file:
        file.write(script);file.flush()
        run=subprocess.run([singular,"-q",file.name],check=True,
                           capture_output=True,text=True)
    assert "?" not in run.stdout and "RK_EXACT_UNIT" in run.stdout.splitlines()


def check_distinct_middle_both_proper_single_zero_both_left():
    """Exclude both middle partners on the left with F(1)=0."""
    z,q,S,P=sp.symbols("z q S P")
    D=X**2-S*X+P
    # Proper roots x,y of the cubic p are both on the left. Scale by
    # P=xy, so the constant coefficient of the remaining linear factor
    # is -1, and the coefficient of X^2 in F is P.
    F=X**2*(X-1)*D*(q*X-1)
    M=distinct_middle_joint_moment_matrix(F)
    eq=[M[list(i),:].det(method="domain-ge")
        for i in combinations(range(6),5)]
    D6=sp.Poly(sp.jacobi(6,1,1,2*X-1),X).monic().as_expr()
    J=primitive(F)
    r=sp.Poly(sp.rem(J,D,X),X)
    t=sp.Poly(sp.rem(X*D6,D,X),X)
    eq.append(r.nth(0)*t.nth(1)-r.nth(1)*t.nth(0))
    # The terminal coefficient of the primitive relation is fixed
    # by F_2=P and D(0)=P. All four-column minors must vanish.
    A=sp.Matrix([[sp.Poly(w,X).nth(k) for w in
                   (F,X*F,-J,D*sp.diff(F,X)-2*P**2*X*D6/D6.subs(X,0))]
                 for k in range(2,8)])
    eq.extend(A[list(i),:].det(method="domain-ge")
              for i in combinations(range(6),4))
    sat=q*P*(1-S+P)*(S*S-4*P)
    guard=sp.Poly(sat,q,S,P,domain=sp.QQ)
    def strip(f):
        f=sp.Poly(sp.cancel(f).as_numer_denom()[0],q,S,P,domain=sp.QQ)
        while not f.is_zero:
            g=sp.gcd(f,guard)
            if g.total_degree()==0:break
            f=f.exquo(g)
        return f.as_expr()
    eq=[strip(f) for f in eq if f]
    exact_unit_ideal(eq+[1-z*sat],(z,q,S,P))
    print("Both proper, single zero, both partners left: "
          "exact rational unit ideal.")

def exact_field_presentation(equations,variables,degree):
    """A fast rational parametrization with independent exact completeness.

    A dimension computation in the original rational quotient, together
    with an explicitly checked surjection onto an irreducible field of
    that dimension, proves that the parametrization loses no solutions.
    """
    import ast,math,os,shutil,subprocess,tempfile
    from flint import fmpq,fmpq_poly,fmpz_poly
    singular=os.getenv("RK_SINGULAR") or shutil.which("Singular")
    msolve=os.getenv("RK_MSOLVE") or shutil.which("msolve")
    ps=[sp.Poly(f,*variables,domain=sp.QQ).clear_denoms()[1]
        for f in equations]
    if singular and msolve:
        polynomials=[str(p.as_expr()).replace("**","^") for p in ps]
        script=("ring rr=0,("+",".join(map(str,variables))+"),dp;\n"
                "option(redSB);\nideal I="+",".join(polynomials)+";\n"
                'ideal G=std(I);\nif(dim(G)==0 && vdim(G)==%d){'
                'print("RK_EXACT_DIMENSION");};\nquit;\n'%degree)
        with tempfile.TemporaryDirectory() as tmp:
            from pathlib import Path
            tmp=Path(tmp)
            (tmp/"check.sing").write_text(script)
            run=subprocess.run([singular,"-q",str(tmp/"check.sing")],
                               check=True,capture_output=True,text=True)
            assert "?" not in run.stdout
            assert "RK_EXACT_DIMENSION" in run.stdout.splitlines()
            (tmp/"input").write_text(",".join(map(str,variables))+"\n0\n"+
                ",\n".join(p.replace(" ","") for p in polynomials)+"\n")
            subprocess.run([msolve,"-f",str(tmp/"input"),"-o",str(tmp/"output"),
                            "-P","1","-l","2"],check=True,capture_output=True)
            # Parse just the rational-parametrization list, not the
            # illustrative real-root intervals printed afterwards.
            full=(tmp/"output").read_text().rstrip().rstrip(":")
            item=ast.parse(full,mode="eval").body.elts[1]
            v=ast.literal_eval(ast.get_source_segment(full,item))
        n=len(variables)
        assert v[:3]==[0,n,degree] and v[3]==list(map(str,variables))
        assert v[4]==[0]*(n-1)+[1] and v[5][0]==1
        data=v[5][1]
        g=fmpq_poly(data[0][1]);den=fmpz_poly(data[1][1])
        assert len(data[2])==n-1
        scale=math.lcm(*(abs(c) for _,c in data[2]))
        nums=[-fmpz_poly(poly[1])*(scale//c) for poly,c in data[2]]
        den*=scale
    else:
        # Pure-Python exact fallback; it may be much slower.
        G=sp.groebner([p.as_expr() for p in ps],*variables,
                      domain=sp.QQ,order="grevlex")
        assert G.is_zero_dimensional
        L=G.fglm("lex")
        assert len(L.polys)==len(variables)
        x=variables[-1]
        g0=sp.Poly(L.exprs[-1],x,domain=sp.QQ)
        g=fmpq_poly([fmpq(str(g0.nth(i))) for i in range(g0.degree()+1)])
        rationals=[]
        for v,expr in zip(variables[:-1],L.exprs[:-1]):
            assert expr.free_symbols<={v,x}
            p=sp.Poly(expr,v)
            assert p.degree()==1 and p.LC()==1
            rationals.append(sp.Poly(-expr.subs(v,0),x,domain=sp.QQ))
        scale=math.lcm(*(int(c.q) for r in rationals for c in r.all_coeffs()))
        nums=[fmpz_poly([int(scale*r.nth(i)) for i in range(r.degree()+1)])
              for r in rationals]
        den=fmpz_poly([scale])
    assert g.degree()==degree and fmpq_poly(den).gcd(g).degree()==0
    x=variables[-1]
    assert sp.Poly.from_list([sp.Rational(str(c)) for c in reversed(list(g))],
                             x,domain=sp.QQ).is_irreducible
    # Exact substitution of every original equation after clearing the
    # common parameter denominator. No reliance on the reconstruction
    # or on a finite-field-only basis/point computation.
    vals=nums+[fmpz_poly([0,1]),den]
    for p in ps:
        power=max(sum(t[:-1]) for t,c in p.terms())
        powers=[]
        for val,n in zip(vals,list(p.degree_list())+[power]):
            row=[fmpz_poly([1])]
            for _ in range(n):row.append(row[-1]*val)
            powers.append(row)
        out=fmpz_poly()
        for t,c in p.terms():
            term=fmpz_poly([int(c)])
            for row,k in zip(powers,t+(power-sum(t[:-1]),)):term*=row[k]
            out+=term
        assert (fmpq_poly(out)%g).is_zero()
    return g,den,nums


def check_distinct_middle_both_proper_single_zero_one_left():
    """One left middle partner makes a verified degree-150 field."""
    from flint import nmod_poly
    z,q,r,x,y=sp.symbols("z q r x y")
    D=(X-x)*(X-y)
    F=X**2*(X-1)*(X-x)*(q*X**2+r*X+1)
    M=distinct_middle_joint_moment_matrix(F)
    eq=[M[list(i),:].det(method="domain-ge")
        for i in combinations(range(6),5)]
    D6=sp.Poly(sp.jacobi(6,1,1,2*X-1),X).monic().as_expr()
    A=sp.Matrix([[sp.Poly(w,X).nth(k) for w in
                   (F,X*F,-primitive(F),
                    D*sp.diff(F,X)-2*x*x*y*X*D6/D6.subs(X,0))]
                 for k in range(2,8)])
    B=A[[0,1,5],:3]
    assert B.det()==4*x*x*q/21
    T=(A[[2,3,4],3]-A[[2,3,4],:3]*B.inv()*A[[0,1,5],3]).applyfunc(
        lambda f:sp.cancel(x*q*f))
    # The remaining column is affine in the other middle label y.
    TT=sp.Matrix([[sp.Poly(w,y).nth(i) for i in (0,1)] for w in T])
    eq.extend(TT[list(i),:].det(method="domain-ge")
              for i in combinations(range(3),2))
    sat=q*x*(x-1)
    guard=sp.Poly(sat,q,r,x,domain=sp.QQ)
    def strip(f):
        f=sp.Poly(sp.cancel(f).as_numer_denom()[0],q,r,x,domain=sp.QQ)
        while not f.is_zero:
            g=sp.gcd(f,guard)
            if g.total_degree()==0:break
            f=f.exquo(g)
        return f.as_expr()
    eq=[strip(f) for f in eq if f]+[1-z*sat]
    g,den,num=exact_field_presentation(eq,(z,q,r,x),150)
    prime,xx=1009,140
    def mod(f):
        cs=[sp.Rational(str(c)) for c in f]
        assert all(int(c.q)%prime for c in cs)
        return nmod_poly([int(c.p)*pow(int(c.q),-1,prime)%prime
                          for c in cs],prime)
    assert mod(g)(xx)==0
    dv=int(mod(den)(xx));assert dv
    zz,qq,rr=[int(mod(p)(xx))*pow(dv,-1,prime)%prime for p in num]
    assert zz*qq*xx*(xx-1)%prime==1
    Xp=nmod_poly([0,1],prime)
    F0=Xp**2*(Xp-1)*(Xp-xx)*(qq*Xp**2+rr*Xp+1)*pow(xx,-1,prime)
    assert F0.degree()==6
    FF,GG,H,K,D,D5,D6=proper_scalar_from_coefficients(
        *(int(F0[i]) for i in range(3,7)),prime)
    assert int(FF(1))==0
    assert proper_scalar_hull_rank_mod(
        [FF*K,-D*GG*H,-FF*D6],D5,D6,D,prime)==(15,15)
    print("Both proper, single zero, one left partner: exact quotient "
          "dimension 150, irreducible field presentation verified, "
          "good residue (1009,140), hull rank 15/15.")

def check_proper_curve_pivot_hull(L,prime,dd,derivative):
    """Common finite-field rank check for the two endpoint curves."""
    def coef(vals,d):
        a,b=vals
        c=(-(2+3*a+4*b+6*d)*pow(5,-1,prime) if derivative else -1-a-b-d)
        return a,b,c%prime
    FF,GG,H,K,D,D5,D6=proper_scalar_good_residue(L,prime,dd,coef)
    if not derivative:
        assert proper_scalar_hull_rank_mod(
            [FF*K,-D*GG*H,-FF*D6],D5,D6,D,prime)==(15,15)
    else:
        R=FF-int(FF(1))*pow(int(D6(1)),-1,prime)*D6
        T=K-int(K(0))*pow(int(D6(0)),-1,prime)*D6
        for product in (FF*K,R*T):
            assert proper_scalar_hull_rank_mod(
                [product,-D*GG*H],D5,D6,D,prime)==(5,5)


def check_distinct_middle_both_proper_single_zero_pivot(derivative=False):
    """The first two projected rows give a nonzero center determinant."""
    from flint import fmpq,fmpq_poly
    from types import SimpleNamespace
    z,a,b,d=sp.symbols("z a b d")
    F=X**2+a*X**3+b*X**4+((-1-a-b-d) if not derivative
                                  else -(2+3*a+4*b+6*d)/5)*X**5+d*X**6
    M=distinct_middle_joint_moment_matrix(F)
    A=proper_primitive_pencil(F);B=A[[0,1,5],[2,3,4]]
    T=(A[[2,3,4],[0,1,5]]-A[[2,3,4],[2,3,4]]*B.inv()*A[[0,1,5],[0,1,5]]
       ).applyfunc(lambda q:sp.cancel(d*q))
    delta=sp.cancel(T[:2,:2].det()/d)
    eq=[M[list(i),:].det(method="domain-ge") for i in combinations(range(6),5)]
    G=sp.groebner(eq+[1-z*d,delta],z,a,b,d,domain=sp.QQ,order="grevlex")
    assert G.is_zero_dimensional
    L=G.fglm("lex")
    assert len(L.polys)==4
    p=sp.Poly(L.exprs[-1],d,domain=sp.QQ)
    factors=p.factor_list()[1]
    assert sorted((f.degree(),e) for f,e in factors)==[(14,1),(45,1)]
    for f,_ in factors:
        # Reduce the rational coefficient expressions modulo each
        # irreducible factor before taking a good number-field residue.
        cs=[]
        for v,expr in zip((z,a,b),L.exprs[:-1]):
            assert expr.free_symbols<={v,d}
            assert sp.Poly(expr,v).degree()==1 and sp.Poly(expr,v).LC()==1
            cs.append(sp.Poly(-expr.subs(v,0),d,domain=sp.QQ).rem(f))
        if f.degree()==14:
            LL=SimpleNamespace(gens=L.gens,exprs=[
                v-c.as_expr() for v,c in zip((z,a,b),cs)]+[f.as_expr()])
            prime,dd=(1009,531) if derivative else (1009,709)
            check_proper_curve_pivot_hull(LL,prime,dd,derivative)
        else:
            # This entire degree-45 component loses rank of the two
            # center-parameter columns. The consistent deficient
            # primitive pencils have already been excluded.
            def fp(f):
                p=sp.Poly(f,d,domain=sp.QQ)
                return fmpq_poly([fmpq(str(p.nth(i))) for i in range(p.degree()+1)])
            g=fp(f.as_expr());aa,bb=map(lambda c:fp(c.as_expr()),cs[1:])
            dd=fmpq_poly([0,1])
            def ev(f):
                p=sp.Poly(f,a,b,d,domain=sp.QQ)
                out=fmpq_poly()
                for exps,c in p.terms():
                    term=fmpq_poly([fmpq(str(c))])
                    for v,k in zip((aa,bb,dd),exps):term=term*v**k%g
                    out=(out+term)%g
                return out
            for i,j in combinations(range(3),2):
                assert ev(sp.cancel(T[i,0]*T[j,1]-T[j,0]*T[i,1])).is_zero()
    print(f"{'Derivative-zero' if derivative else 'Single-zero'} first center pivot: "
          "degree-14 hull exclusion and degree-45 deficient-center component.")
    return {f.degree():f.monic() for f,_ in factors}

def check_distinct_middle_both_proper_single_zero_moment_pivot(derivative=False):
    """The first four rows and columns give a nonzero opposite pivot."""
    from types import SimpleNamespace
    z,a,b,d=sp.symbols("z a b d")
    F=X**2+a*X**3+b*X**4+((-1-a-b-d) if not derivative
                                  else -(2+3*a+4*b+6*d)/5)*X**5+d*X**6
    M=distinct_middle_joint_moment_matrix(F)
    eq=[M[list(i),:].det(method="domain-ge") for i in combinations(range(6),5)]
    eq.append(M[:4,:4].det(method="domain-ge"))
    G=sp.groebner(eq+[1-z*d],z,a,b,d,domain=sp.QQ,order="grevlex")
    assert G.is_zero_dimensional
    L=G.fglm("lex")
    assert len(L.polys)==4
    p=sp.Poly(L.exprs[-1],d,domain=sp.QQ)
    factors=p.factor_list()[1]
    assert sorted((f.degree(),e) for f,e in factors)==[
        (1,1),(1,2),(1,3),(1,4),(10,2),(30,1)]
    linear=set()
    for f,_ in factors:
        cs=[]
        for v,expr in zip((z,a,b),L.exprs[:-1]):
            assert expr.free_symbols<={v,d}
            assert sp.Poly(expr,v).degree()==1 and sp.Poly(expr,v).LC()==1
            cs.append(sp.Poly(-expr.subs(v,0),d,domain=sp.QQ).rem(f))
        if f.degree()==1:
            dd=-f.nth(0)/f.nth(1);linear.add(dd)
            zz,aa,bb=[p.eval(dd) for p in cs]
            model=F.subs({a:aa,b:bb,d:dd})
            H=[sum(t[j]*(X-1)*X**j for j in range(5))
               for t in distinct_middle_joint_moment_matrix(model).nullspace()]
            assert H and all(sp.Poly(h,X).degree()<5 for h in H)
        else:
            LL=SimpleNamespace(gens=L.gens,exprs=[
                v-c.as_expr() for v,c in zip((z,a,b),cs)]+[f.as_expr()])
            if derivative:
                prime,dd=(1009,511) if f.degree()==10 else (1019,596)
            else:
                prime,dd=(1009,923) if f.degree()==10 else (1013,732)
            check_proper_curve_pivot_hull(LL,prime,dd,derivative)
    assert linear==({sp.Rational(10),sp.Rational(55,4),sp.Rational(55,3),
                     sp.Rational(143,6)} if derivative else
                    {sp.Rational(12),sp.Rational(33,2),sp.Rational(22),sp.Rational(143,5)})
    print(f"{'Derivative-zero' if derivative else 'Single-zero'} first moment pivot: "
          "four low-degree rational opposite models and degree-10/30 hull exclusions.")
    return {f.degree():f.monic() for f,_ in factors if f.degree()>1}

def exact_curve_norm_matrices(eq,variables,dimension,jobs,guard_exprs,lex_guard_exprs):
    """Exact specialized finite-algebra multiplication norms with guarded lifts."""
    import os,shutil,subprocess,tempfile
    from flint import fmpz_poly
    a,b,d=variables
    polynomials=[str(sp.Poly(q,a,b,d,domain=sp.QQ).clear_denoms()[1]
                     .as_expr()).replace("**","^") for q in eq]
    singular=os.getenv("RK_SINGULAR") or shutil.which("Singular")
    assert singular, "The rational-function norm check requires Singular (RK_SINGULAR)."

    # Verify exact lifts of both bases into I. To specialize division,
    # record all nonconstant denominators of their coefficients and of
    # the lifts, and the leading coefficients of the bases. The lex
    # leading a coefficient is not a division guard here; that relation
    # is only used at the final good residue.
    script=(f"ring rr=(0,{d}),({a},{b}),dp;\noption(redSB);\n"
            "ideal I="+",".join(polynomials)+";\n"
            'ideal G=std(I);\nshort=0;\nprint("DIM:"+string(vdim(G)));\n'
             'ideal R=reduce(I,G);int reverse=1;for(int i=1;i<=size(R);i++){if(R[i]!=0){reverse=0;};};print("REVERSE:"+string(reverse));\n'
            'matrix C=lift(I,G);matrix MB[1][size(I)]=I;'
            'matrix GG[1][size(G)]=G;matrix EE=MB*C-GG;\n'
            'int i,j;int ok=1;poly f;number c;\n'
            'for(j=1;j<=size(G);j++){if(EE[1,j]!=0){ok=0;};};\n'
            'print("DP_LIFT:"+string(ok));\n'
            'for(i=1;i<=nrows(C);i++){for(j=1;j<=ncols(C);j++){'
            'f=C[i,j];while(f!=0){c=denominator(leadcoef(f));'
            'print("GUARD:"+string(c));f=f-lead(f);};};};\n'
            'for(i=1;i<=size(G);i++){'
            'print("GUARD:"+string(numerator(leadcoef(G[i]))));'
            'f=G[i];while(f!=0){print("GUARD:"+string(denominator(leadcoef(f))));'
            'f=f-lead(f);};};\n'
            'ideal K=kbase(G);int hasone=0;for(i=1;i<=size(K);i++){'
            'if(K[i]==1){hasone=1;};};print("ONE:"+string(hasone));\n'
            'poly E;\n')
    for key,setup,expression in jobs:
        script+=setup+f"E=reduce({expression},G);\n"
        script+=('for(i=1;i<=size(K);i++){f=reduce(E*K[i],G);'
                 'for(j=1;j<=size(K);j++){c=0;poly F=f;while(F!=0){'
                 'if(leadmonom(F)==K[j]){c=leadcoef(F);break;};F=F-lead(F);};'
                 'kill F;print("ENTRY:'+key+':"+string(j)+":"+string(i)+":"+'
                 'string(numerator(c))+":"+string(denominator(c)));};};\n')
    script+=(
            f'ring rl=(0,{d}),({a},{b}),lp;ideal L=fglm(rr,G);short=0;\n'
            'ideal II=fetch(rr,I);matrix C=lift(II,L);'
            'matrix B[1][size(II)]=II;matrix LL[1][size(L)]=L;matrix EE=B*C-LL;\n'
            'int i,j;int ok=1;poly f;number c;\n'
            'for(j=1;j<=size(L);j++){if(EE[1,j]!=0){ok=0;};};'
            'print("LEX_LIFT:"+string(ok));\n'
            'for(i=1;i<=nrows(C);i++){for(j=1;j<=ncols(C);j++){'
            'f=C[i,j];while(f!=0){print("LEXGUARD:"+string(denominator(leadcoef(f))));'
            'f=f-lead(f);};};};\n'
            'for(i=1;i<=size(L);i++){print("LEX:"+string(L[i]));f=L[i];'
            'while(f!=0){print("LEXGUARD:"+string(denominator(leadcoef(f))));'
            'f=f-lead(f);};};\nquit;\n')
    with tempfile.NamedTemporaryFile(mode="w",suffix=".sing") as file:
        file.write(script);file.flush()
        run=subprocess.run([singular,"-q",file.name],check=True,
                           capture_output=True,text=True)
    lines=run.stdout.splitlines()
    assert "?" not in run.stdout, "\n".join(l for l in lines if "?" in l)[:2000]
    assert all(t in lines for t in (f"DIM:{dimension}","DP_LIFT:1","LEX_LIFT:1","ONE:1","REVERSE:1"))
    def zpoly(text):
        return singular_integer_univariate(text,str(d))
    guards=[zpoly(str(g)) for g in guard_exprs]
    lex_guards=[zpoly(str(g)) for g in lex_guard_exprs]
    def supported(poly,allowed):
        assert not poly.is_zero()
        while poly.degree()>0:
            g=fmpz_poly([1])
            for q in allowed:
                g*=poly.gcd(q)
            # Recompute one factor at a time, in case they overlap.
            if g.degree()==0:return False
            g=poly.gcd(g)
            poly=poly//g
        return True
    for line in lines:
        if line.startswith("GUARD:"):
            assert supported(zpoly(line[6:]),guards)
        elif line.startswith("LEXGUARD:"):
            assert supported(zpoly(line[9:]),lex_guards)
    lex=[sp.Poly(sp.sympify(l[4:].replace("^","**")),a,b,d,domain=sp.QQ)
         for l in lines if l.startswith("LEX:")]
    assert len(lex)==2 and lex[0].degree_list()[:2]==(0,dimension)
    assert lex[1].degree(a)==1
    assert sp.Poly(lex[1].as_expr(),a).LC().free_symbols<={d}
    matrices={key:[[None]*dimension for _ in range(dimension)] for key,_,_ in jobs}
    for line in lines:
        if line.startswith("ENTRY:"):
            _,key,i,j,n,q=line.split(":")
            matrices[key][int(i)-1][int(j)-1]=(zpoly(n),zpoly(q))

    def determinant(matrix):
        assert all(e is not None for row in matrix for e in row)
        integer=[]
        for row in matrix:
            den=fmpz_poly([1])
            for n,q in row:
                assert supported(q,guards)
                den=den*q//den.gcd(q)
            integer.append([n*(den//q) for n,q in row])
            common=integer[-1][0]
            for v in integer[-1][1:]:common=common.gcd(v)
            assert common.degree()==0
            integer[-1]=[v//common for v in integer[-1]]
        previous=fmpz_poly([1]);sign=1
        for k in range(dimension-1):
            if not integer[k][k]:
                i=next(i for i in range(k+1,dimension) if integer[i][k])
                integer[k],integer[i]=integer[i],integer[k];sign=-sign
            pivot=integer[k][k]
            for i in range(k+1,dimension):
                for j in range(k+1,dimension):
                    numerator=pivot*integer[i][j]-integer[i][k]*integer[k][j]
                    q,r=divmod(numerator,previous)
                    assert not r
                    integer[i][j]=q
            for i in range(k+1,dimension):integer[i][k]=fmpz_poly()
            previous=pivot
        return integer[-1][-1]*sign

    return {key:determinant(matrix) for key,matrix in matrices.items()},lex,guards

def proper_curve_norm_data(derivative=False):
    """Exact finite-algebra norm of a necessary both-right partner equation.

    Work over QQ(d), with a fixed free moment algebra of dimension 12.
    Singular supplies exact division and explicit lifts into the moment
    ideal. FLINT computes the cleared polynomial determinant.
    """
    from flint import fmpq,fmpq_mpoly_ctx
    a,b,d=sp.symbols("a b d")
    F=X**2+a*X**3+b*X**4+((-1-a-b-d) if not derivative
                                  else -(2+3*a+4*b+6*d)/5)*X**5+d*X**6
    M=distinct_middle_joint_moment_matrix(F)
    A=proper_primitive_pencil(F);B=A[[0,1,5],[2,3,4]]
    T=(A[[2,3,4],[0,1,5]]-A[[2,3,4],[2,3,4]]*B.inv()*A[[0,1,5],[0,1,5]]
       ).applyfunc(lambda q:sp.cancel(d*q))
    Q=fmpq_mpoly_ctx.get(("a","b","d"),"lex")
    def fl(f):
        return Q.from_dict({t:fmpq(int(c.p),int(c.q)) for t,c in
                            sp.Poly(f,a,b,d,domain=sp.QQ).terms()})
    delta=fl(T[:2,:2].det())
    sn=fl(-T[0,2]*T[1,1]+T[1,2]*T[0,1])
    pn=fl(-T[0,0]*T[1,2]+T[1,0]*T[0,2])
    common=delta.gcd(sn).gcd(pn)
    assert common.total_degree()==1
    assert common%fl(d)==0
    delta,sn,pn=delta/common,sn/common,pn/common
    D6=sp.Poly(sp.jacobi(6,1,1,2*X-1),X).monic().as_expr()
    def coeffs(P):
        # Clear only rational denominators, preserving the scalar roots.
        f=sp.Poly(P,X,a,b,d,domain=sp.QQ).clear_denoms()[1].as_expr()
        coeff=sp.Poly(f,X)
        return [fl(coeff.nth(i)) for i in reversed(range(coeff.degree()+1))]
    def rem(cs):
        # Homogeneous remainders modulo X^2-(sn/delta)X+pn/delta.
        A=Q.constant(0);B=Q.constant(0);Z=Q.constant(1)
        for c in cs:
            A,B=c*Z-pn*B,delta*A+sn*B
            Z*=delta
        return A,B
    C=M[:4,:]
    cofs=[(-1)**i*C[:,[j for j in range(5) if j!=i]].det(method="domain-ge")
          for i in range(5)]
    H=(X-1)*sum(q*X**i for i,q in enumerate(cofs))
    K=primitive(H).subs(X,1)-primitive(H)
    recipes={}
    jobs=[]
    if derivative:
        # Evaluate factored remainders inside the moment algebra.
        # This is much cheaper than reducing a fully expanded product.
        prelude=(f"poly de=reduce({delta},G);poly sn=reduce({sn},G);"
                 f"poly pn=reduce({pn},G);poly Z,A,B,U,V,R0,R1,T0,T1;\n")
        def reduce_rem(name,cs):
            lines=["Z=1;A=0;B=0;"]
            for c in cs:
                lines.append(f"U=reduce(({c})*Z-pn*B,G);"
                             "V=reduce(de*A+sn*B,G);A=U;B=V;Z=reduce(Z*de,G);")
            lines.append(f"{name}0=A;{name}1=B;")
            return "\n".join(lines)+"\n"
        for corr in (0,1):
            R=F-(F.subs(X,1)*D6/D6.subs(X,1) if corr else 0)
            T=K-(K.subs(X,0)*D6/D6.subs(X,0) if corr else 0)
            rc=coeffs(sp.cancel(R/(X-1 if corr else X**2)))
            tc=coeffs(sp.cancel(T/(X if corr else (X-1)**2)))
            recipes[corr]=(delta,sn,pn,rc,tc)
            jobs.append((str(corr)+"0",prelude+reduce_rem("R",rc)+reduce_rem("T",tc),
                         "de*reduce(R0*T0,G)-pn*reduce(R1*T1,G)"))
            prelude=""
            jobs.append((str(corr)+"1","",
                         "de*reduce(R0*T1+R1*T0,G)+sn*reduce(R1*T1,G)"))
    else:
        D0,D1=rem(coeffs(D6))
        A0,A1=rem(coeffs(K))
        E=A0*D1-A1*D0
        # The first center and moment pivots are already known nonzero.
        while True:
            g=E.gcd(delta)
            if g.is_constant():break
            E=E/g
        E=E/E.leading_coefficient()
        assert E.total_degree()==29
        recipes[0]=E
        jobs.append(("00","",str(E)))
    eq=[M[list(i),:].det(method="domain-ge") for i in combinations(range(6),5)]
    quadratic=(3672*d**2-371371*d+3006003 if derivative else
               2430*d**2-130977*d+847847)
    cubic=(2916*d**3+3548259*d**2+49384335*d-1432861430 if derivative else
           2430*d**3+2166021*d**2+17177160*d-716430715)
    dets,lex,guards=exact_curve_norm_matrices(
        eq,(a,b,d),12,jobs,[d,quadratic,cubic],[d])
    def sympoly(f):
        return sp.Poly.from_list(list(reversed(list(map(int,f)))),d,
                                 domain=sp.QQ).monic()
    result={}
    for corr in recipes:
        det=dets[str(corr)+"0"]
        if derivative:
            other=dets[str(corr)+"1"]
            assert (det.degree(),other.degree())==((1096,1118) if corr==0 else (1320,1320))
            print(f"Derivative curve correction {corr}: norm degrees "
                  f"{det.degree()}/{other.degree()}.",flush=True)
            det=det.gcd(other)
            expected=([(1,478),(2,12),(10,1),(14,9),(30,1),(45,2)] if corr==0
                      else [(1,572),(2,12),(10,1),(14,11),(30,1),(45,2)])
        else:
            assert det.degree()==678
            expected=[(1,299),(2,12),(10,1),(14,5),(30,1),(245,1)]
        factors=det.factor()[1]
        assert sorted((p.degree(),e) for p,e in factors)==expected
        factors={f.degree():sympoly(f) for f,e in factors}
        assert factors[1].as_expr()==d
        assert factors[2]==sympoly(guards[1])
        result[corr]=factors
    return result,lex,recipes,guards

def proper_curve_residue_gcd(lex,recipe,degree,prime,clock):
    """Reduce the necessary equations in a triangular finite fiber.

    The first relation defines the monic polynomial in the second
    coordinate; the second solves for the first coordinate. A residue
    gcd bounds the exact number-field quotient dimension from above.
    """
    from flint import nmod_poly
    def red(q):
        q=sp.Rational(q)
        assert int(q.q)%prime
        return int(q.p)*pow(int(q.q),-1,prime)%prime
    assert all(i==0 for i,j,k in lex[0].monoms())
    assert all(i==0 or (i==1 and j==0) for i,j,k in lex[1].monoms())
    def spec(poly):
        out={}
        for (i,j,k),c in poly.terms():
            out[i,j]=(out.get((i,j),0)+red(c)*pow(clock,k,prime))%prime
        return out
    L1,L2=map(spec,lex)
    def bpoly(terms):
        return nmod_poly([terms.get((0,i),0)
                          for i in range(max(i for _,i in terms)+1)],prime)
    B=bpoly(L1);A0=bpoly(L2);A1=L2[1,0]
    assert B.degree()==degree and A1
    A=(-A0*pow(A1,-1,prime))%B
    Bb=nmod_poly([0,1],prime)
    def evaluate(E):
        terms=E.to_dict()
        if not terms:return nmod_poly([],prime)
        powsA=[nmod_poly([1],prime)];powsB=powsA.copy()
        for i in range(max(t[0] for t in terms)):powsA.append(powsA[-1]*A%B)
        for i in range(max(t[1] for t in terms)):powsB.append(powsB[-1]*Bb%B)
        R=nmod_poly([],prime)
        for (i,j,k),c in terms.items():
            R=(R+powsA[i]*powsB[j]*(red(sp.Rational(str(c)))
                                   *pow(clock,k,prime)%prime))%B
        return R
    if isinstance(recipe,tuple):
        delta,sn,pn,rc,tc=recipe
        de,ss,pp=map(evaluate,(delta,sn,pn))
        def rem(cs):
            U=nmod_poly([],prime);V=U;Z=nmod_poly([1],prime)
            for c in cs:
                U,V=(evaluate(c)*Z-pp*V)%B,(de*U+ss*V)%B
                Z=Z*de%B
            return U,V
        R0,R1=rem(rc);T0,T1=rem(tc)
        E0=(de*R0*T0-pp*R1*T1)%B
        E1=(de*(R0*T1+R1*T0)+ss*R1*T1)%B
        g=B.gcd(E0).gcd(E1)
    else:
        g=B.gcd(evaluate(recipe))
    return g,A


def check_distinct_middle_both_proper_single_zero_both_right(
        center_factors=None,moment_factors=None,derivative=False):
    """Exclude the last single-zero inventory by a verified curve norm."""
    from flint import nmod_poly
    a,b,d=sp.symbols("a b d")
    if center_factors is None:
        center_factors=check_distinct_middle_both_proper_single_zero_pivot(derivative=derivative)
    if moment_factors is None:
        moment_factors=check_distinct_middle_both_proper_single_zero_moment_pivot(derivative=derivative)
    factor_sets,lex,recipes,guards=proper_curve_norm_data(derivative)
    F=X**2+a*X**3+b*X**4+((-1-a-b-d) if not derivative
                                  else -(2+3*a+4*b+6*d)/5)*X**5+d*X**6
    M=distinct_middle_joint_moment_matrix(F)
    eq=[M[list(i),:].det(method="domain-ge") for i in combinations(range(6),5)]

    def red(q,prime):
        q=sp.Rational(q)
        assert int(q.q)%prime
        return int(q.p)*pow(int(q.q),-1,prime)%prime

    def hull(aa,bb,dd,prime,corr=0):
        cc=(-(2+3*aa+4*bb+6*dd)*pow(5,-1,prime) if derivative else
            -1-aa-bb-dd)%prime
        FF,GG,H,K,D,D5,D6=proper_scalar_from_coefficients(aa,bb,cc,dd,prime)
        if derivative:
            R=FF-int(FF(1))*pow(int(D6(1)),-1,prime)*D6 if corr else FF
            T=K-int(K(0))*pow(int(D6(0)),-1,prime)*D6 if corr else K
            assert proper_scalar_hull_rank_mod([R*T,-D*GG*H],D5,D6,D,prime)==(5,5)
        else:
            assert proper_scalar_hull_rank_mod(
                [FF*K,-D*GG*H,-FF*D6],D5,D6,D,prime)==(15,15)

    # Treat exceptional denominators separately, using the entire
    # moment fiber, not just the particular branch of a failed pivot.
    residues=((1021,671),(1009,663)) if derivative else ((1013,999),(1019,227))
    for guard,degree,(prime,aa) in zip(guards[1:],(24,36),residues):
        guard=sp.Poly.from_list(list(reversed(list(map(int,guard)))),d,domain=sp.QQ)
        G=sp.groebner(eq+[guard.as_expr()],d,b,a,
                      domain=sp.QQ,order="grevlex")
        assert G.is_zero_dimensional
        L=G.fglm("lex")
        assert len(L.polys)==3
        q=sp.Poly(L.exprs[-1],a,domain=sp.QQ)
        assert q.degree()==degree and q.is_irreducible
        def ev(p):
            p=sp.Poly(p,a,domain=sp.QQ)
            return int(nmod_poly([red(p.nth(i),prime) for i in range(p.degree()+1)],
                                 prime)(aa))
        assert ev(q.as_expr())==0
        vals=[]
        for v,p in zip((d,b),L.exprs[:-1]):
            assert p.free_symbols<={v,a}
            assert sp.Poly(p,v).degree()==1 and sp.Poly(p,v).LC()==1
            vals.append(ev(-p.subs(v,0)))
        dd,bb=vals
        for corr in recipes:hull(aa,bb,dd,prime,corr)
        print(f"Curve guard: degree {degree}, residue ({prime},{aa}), full hull rank.")

    # A root of the projected pivot polynomial need not itself have
    # a failed pivot. Resolve the whole specialized moment algebra at
    # EACH norm factor. A residue with gcd degree one proves exact
    # quotient dimension at most one; nonempty actual fibers therefore
    # have dimension exactly one, and reduce to that unique residue.
    candidates=({14:(1009,531),10:(1009,511),30:(1019,596),45:(1013,832)}
                if derivative else
                {14:(1009,709),10:(1009,923),30:(1013,732),245:(1019,874)})
    for corr,factors in factor_sets.items():
        assert factors[14]==center_factors[14]
        assert factors[10]==moment_factors[10]
        assert factors[30]==moment_factors[30]
        for degree,(prime,dd) in candidates.items():
            q=factors[degree]
            assert q.is_irreducible
            def dp(p):
                return nmod_poly([red(p.nth(i),prime) for i in range(p.degree()+1)],prime)
            assert dp(q)(dd)==0
            g,A=proper_curve_residue_gcd(lex,recipes[corr],12,prime,dd)
            assert g.degree()==1
            bb=-int(g[0])*pow(int(g[1]),-1,prime)%prime
            aa=int(A(bb))
            if degree==45:
                # The exact triangular basis of the failed center
                # pivot supplies one solution over this degree-45
                # field with delta=0. Both homogeneous remainders
                # vanish at delta=0: after the first two Horner steps
                # U=V=Z=0. Thus that known solution is the unique
                # candidate (by the residue gcd), and is excluded by
                # the deficient-center proof.
                assert derivative and q==center_factors[45]
                assert len(recipes[corr][3])>=3 and len(recipes[corr][4])>=3
                print(f"Derivative correction {corr}, degree 45: unique "
                      "fiber candidate is the deficient-center branch.")
            else:
                hull(aa,bb,dd,prime,corr)
                print(f"Curve norm correction {corr}, degree {degree}: residue "
                      f"({prime},{dd}), gcd degree one and full hull rank.")
    print("One-derivative-zero curve excluded, both corrections." if derivative else
          "Single-zero both-right chart excluded by exact norm and all fiber checks.")

def repeated_root_curve_data(rows=(0,1,2,3)):
    """Moment and product-remainder data for a proper complete left clock."""
    from flint import fmpq,fmpq_mpoly_ctx
    u,q,r,z=sp.symbols("u q r z")
    F=X**2*(X-z)**2*(q*X**2+r*X+1)
    M=distinct_middle_joint_moment_matrix(F)
    A=proper_primitive_pencil(F/z**2)
    B=A[[0,1,5],[2,3,4]]
    T=(A[[2,3,4],[0,1,5]]-A[[2,3,4],[2,3,4]]*B.inv()*A[[0,1,5],[0,1,5]]
       ).applyfunc(sp.cancel)
    ds=[sp.cancel(v) for v in (T[:2,:2].det(),
                              -T[0,2]*T[1,1]+T[1,2]*T[0,1],
                              -T[0,0]*T[1,2]+T[1,0]*T[0,2])]
    den=sp.lcm([v.as_numer_denom()[1] for v in ds],q,r,z)
    assert den==40*q*z**6
    Q=fmpq_mpoly_ctx.get(("q","r","z"),"lex")
    def fl(f):
        return Q.from_dict({t:fmpq(str(c)) for t,c in
                            sp.Poly(f,q,r,z,domain=sp.QQ).terms()})
    delta,sn,pn=[fl(sp.cancel(v*den)) for v in ds]
    C=M[list(rows),:]
    cofs=[(-1)**i*C[:,[j for j in range(5) if j!=i]].det(method="domain-ge")
          for i in range(5)]
    H=(X-1)*sum(v*X**i for i,v in enumerate(cofs))
    K=primitive(H).subs(X,1)-primitive(H)
    def coeffs(P):
        f=sp.Poly(P,X,q,r,z,domain=sp.QQ).clear_denoms()[1].as_expr()
        c=sp.Poly(f,X)
        return [fl(c.nth(i)) for i in reversed(range(c.degree()+1))]
    recipe=(delta,sn,pn,coeffs(q*X**2+r*X+1),coeffs(sp.cancel(K/(X-1)**2)))
    eq=[M[list(i),:].det(method="domain-ge") for i in combinations(range(6),5)]
    return (u,q,r,z),eq,recipe


def check_distinct_middle_both_proper_repeated_root_jacobi():
    """Exclude a proper complete zero-correction clock on three natural fibers."""
    import os,shutil,subprocess,tempfile
    from flint import nmod_poly
    (u,q,r,z),eq,recipe=repeated_root_curve_data()
    def tex(f):
        return str(sp.Poly(f,u,q,r,z,domain=sp.QQ).clear_denoms()[1]
                   .as_expr()).replace("**","^")
    singular=os.getenv("RK_SINGULAR") or shutil.which("Singular")
    assert singular
    # These are the middle root and quartic factor of shifted P_5^(2,2),
    # and the shifted P_5^(3,1), up to nonzero scalar multipliers.
    guards=[2*z-1,143*z**4-286*z**3+187*z**2-44*z+3,
            1001*z**5-2145*z**4+1650*z**3-550*z**2+75*z-3]
    P=sp.Poly(sp.jacobi(5,2,2,2*z-1),z)
    assert P.monic()==sp.Poly(guards[0]*guards[1],z).monic()
    assert sp.Poly(sp.jacobi(5,3,1,2*z-1),z).monic()==sp.Poly(guards[2],z).monic()
    for guard,deg,prime,zz in zip(guards,(14,14,13),(1009,1019,1009),(505,1015,433)):
        pol=sp.Poly(guard,z,domain=sp.QQ)
        assert pol.is_irreducible
        assert nmod_poly([int(pol.nth(i))%prime for i in range(pol.degree()+1)],
                         prime)(zz)==0
        script=("ring rr=0,(u,q,r,z),dp;option(redSB);ideal I="+
                ",".join(map(tex,eq+[guard,1-u*q*z*(z-1)]))+
                ";ideal G=std(I);print(\"DIM:\"+string(vdim(G)));\n"
                "ring rl=0,(u,q,r,z),lp;ideal L=fglm(rr,G);short=0;"
                "for(int j=1;j<=size(L);j++){print(\"LEX:\"+string(L[j]));};"
                "setring rr;ideal Lp=fetch(rl,L);"
                "int ok=1;for(int j=1;j<=size(Lp);j++){if(reduce(Lp[j],G)!=0){ok=0;};};"
                "print(\"MEMBER:\"+string(ok));quit;\n")
        with tempfile.NamedTemporaryFile(mode="w",suffix=".sing") as f:
            f.write(script);f.flush()
            run=subprocess.run([singular,"-q",f.name],check=True,
                               capture_output=True,text=True)
        lines=run.stdout.splitlines()
        assert "?" not in run.stdout, "\n".join(l for l in lines if "?" in l)[:2000]
        assert f"DIM:{pol.degree()*deg}" in lines and "MEMBER:1" in lines
        basis=[sp.Poly(sp.sympify(l[4:].replace("^","**")),u,q,r,z,domain=sp.QQ)
               for l in lines if l.startswith("LEX:")]
        assert len(basis)==4
        assert sp.Poly(basis[0].as_expr(),z).monic()==pol.monic()
        assert not any(p.degree(u) for p in basis[1:3])
        lex=[sp.Poly(p.as_expr(),q,r,z,domain=sp.QQ) for p in basis[1:3]]
        g,_=proper_curve_residue_gcd(lex,recipe,deg,prime,zz)
        assert g.degree()==0
        print(f"Repeated proper root Jacobi guard degree {pol.degree()}, "
              f"fiber dimension {deg}, residue ({prime},{zz}), gcd degree zero.")


def check_distinct_middle_both_proper_repeated_root_one_left():
    """Exclude zero corrections with a proper complete left clock and one middle partner left."""
    from flint import nmod_poly
    (_,q,r,z),eq,recipe=repeated_root_curve_data()
    delta,sn,pn,_,_=recipe
    setup=(f"poly de=reduce({delta},G);poly sn=reduce({sn},G);poly pn=reduce({pn},G);"
           "poly A=reduce(de-q*pn,G);poly B=reduce(q*sn+r*de,G);")
    jobs=[("small",setup,"de*reduce(A*A,G)+sn*reduce(A*B,G)+pn*reduce(B*B,G)"),
          ("delta","","de")]
    midpoint=2*z-1
    quartic=143*z**4-286*z**3+187*z**2-44*z+3
    quintic=1001*z**5-2145*z**4+1650*z**3-550*z**2+75*z-3
    norms,lex,guards=exact_curve_norm_matrices(
        eq,(q,r,z),15,jobs,[z,midpoint,quartic,quintic],[z,midpoint,quartic])
    assert norms["small"].degree()==2843 and norms["delta"].degree()==961
    factors=norms["small"].factor()[1]
    assert sorted((f.degree(),e) for f,e in factors)==[
        (1,116),(1,220),(4,220),(5,1),(5,206),(10,1),(10,2),
        (45,3),(150,1),(277,1)]
    residues={(5,1):(1013,1006),(10,1):(1019,368),(150,1):(1013,891),
              (277,1):(1019,793),(10,2):(1009,723),(45,3):(1009,1001)}
    def rd(c,p):
        c=sp.Rational(str(c));assert int(c.q)%p
        return int(c.p)*pow(int(c.q),-1,p)%p
    for f,e in factors:
        if any(f.gcd(g).degree()>0 for g in guards):
            # All four guard polynomials are excluded separately.
            continue
        key=(f.degree(),e)
        prime,zz=residues.pop(key)
        assert nmod_poly(list(map(int,f)),prime)(zz)==0
        g,A=proper_curve_residue_gcd(lex,recipe,15,prime,zz)
        if key not in ((150,1),(45,3)):
            assert g.degree()==0
        else:
            assert g.degree()==1
            rr=-int(g[0])*pow(int(g[1]),-1,prime)%prime;qq=int(A(rr))
            if key==(150,1):
                # The norm of delta vanishes on this same irreducible
                # factor. In the guarded specialized finite algebra,
                # a delta-zero point exists. The scaled product
                # remainders vanish there, and the residue quotient
                # has dimension at most one, so any actual candidate
                # is that point. Nonzero Cramer numerators prohibit
                # consistency at this point.
                assert norms["delta"]%f==0
                def ev(P):
                    return sum(rd(c,prime)*pow(qq,i,prime)*pow(rr,j,prime)*
                               pow(zz,k,prime) for (i,j,k),c in P.to_dict().items())%prime
                assert ev(delta)==0 and (ev(sn) or ev(pn))
            else:
                iz=pow(zz,-1,prime)
                aa=(rr-2*iz)%prime;bb=(qq-2*rr*iz+iz**2)%prime
                cc=(rr*iz**2-2*qq*iz)%prime;dd=qq*iz**2%prime
                FF,GG,H,K,D,D5,D6=proper_scalar_from_coefficients(aa,bb,cc,dd,prime)
                assert proper_scalar_hull_rank_mod([FF*K,-D*GG*H],D5,D6,D,prime)==(5,5)
                assert proper_scalar_fixed_hull_rank_mod([FF*K,-D*GG*H],D5,D6,D,prime)==2
        print(f"Repeated proper root one-left factor {key}: residue ({prime},{zz}), gcd degree {g.degree()}.")
    assert not residues
    print("Zero-correction three-split inventory excluded.")
    return norms["small"]


def check_distinct_middle_both_proper_repeated_root_both_right(previous):
    """Exclude zero corrections with a proper complete left clock and both partners right.

    The previous norm excludes E=0 on the entire repeated-root curve,
    so its first center pivot is now necessarily nonzero.
    """
    from flint import nmod_poly
    (_,q,r,z),eq,recipe=repeated_root_curve_data()
    delta,sn,pn,_,tc=recipe
    A=tc[0]*0;B=A;Z=A+1
    for c in tc:A,B,Z=c*Z-pn*B,delta*A+sn*B,Z*delta
    assert (A%delta).is_zero() and (B%delta).is_zero()
    A=A/delta
    midpoint=2*z-1
    quartic=143*z**4-286*z**3+187*z**2-44*z+3
    quintic=1001*z**5-2145*z**4+1650*z**3-550*z**2+75*z-3
    norms,lex,guards=exact_curve_norm_matrices(
        eq,(q,r,z),15,[("K0","",str(A))],
        [z,midpoint,quartic,quintic],[z,midpoint,quartic])
    norm=norms["K0"]
    assert norm.degree()==3591
    factors=norm.factor()[1]
    assert sorted((f.degree(),e) for f,e in factors)==[
        (1,154),(1,262),(4,262),(5,6),(5,258),(45,3),(132,1),(540,1)]
    residues={(132,1):(1009,421),(540,1):(1009,976),(5,6):(1009,858)}
    # With constant first factor the product-remainder gcd tests K alone.
    kre=(delta,sn,pn,[delta*0+1],tc)
    for f,e in factors:
        if any(f.gcd(g).degree()>0 for g in guards):continue
        if previous%f==0:
            # The preceding proof excluded every actual model over
            # each of these factors, not only models with a Q-root.
            continue
        key=(f.degree(),e)
        prime,zz=residues.pop(key)
        assert nmod_poly(list(map(int,f)),prime)(zz)==0
        g,A=proper_curve_residue_gcd(lex,kre,15,prime,zz)
        if key==(540,1):
            assert g.degree()==0
        elif key==(5,6):
            # The first cofactor can vanish on a moment fibre. A
            # second row choice gives independent necessary readings.
            assert g.degree()==6
            _,_,alt=repeated_root_curve_data((0,1,3,4))
            alt=(alt[0],alt[1],alt[2],[alt[0]*0+1],alt[4])
            h,_=proper_curve_residue_gcd(lex,alt,15,prime,zz)
            assert g.gcd(h).degree()==0
        else:
            assert key==(132,1) and g.degree()==1
            rr=-int(g[0])*pow(int(g[1]),-1,prime)%prime;qq=int(A(rr))
            iz=pow(zz,-1,prime)
            aa=(rr-2*iz)%prime;bb=(qq-2*rr*iz+iz**2)%prime
            cc=(rr*iz**2-2*qq*iz)%prime;dd=qq*iz**2%prime
            FF,GG,H,K,D,D5,D6=proper_scalar_from_coefficients(aa,bb,cc,dd,prime)
            assert proper_scalar_hull_rank_mod([FF*K,-D*GG*H],D5,D6,D,prime)==(5,5)
            assert proper_scalar_fixed_hull_rank_mod([FF*K,-D*GG*H],D5,D6,D,prime)==2
        print(f"Repeated proper root both-right factor {key}: residue ({prime},{zz}), gcd degree {g.degree()}.")
    assert not residues
    print("Zero-correction four-split inventories excluded by reflection.")


def single_middle_curve_data(projection=False):
    """The moment-curve equations and two scalar tests for one proper left middle clock."""
    from flint import fmpq, fmpq_mpoly_ctx
    q,r,t,x=sp.symbols("q r t x")
    F=X**2*(X-x)*(q*X**3+r*X**2+t*X-1)
    M=distinct_middle_joint_moment_matrix(F)
    A=proper_primitive_pencil(F/x)
    B=A[[0,1,5],[2,3,4]]
    T=(A[[2,3,4],[0,1,5]]-A[[2,3,4],[2,3,4]]*B.inv()*A[[0,1,5],[0,1,5]]).applyfunc(sp.cancel)
    L=T[:,0]+x*T[:,1];R=T[:,2]-x*x*T[:,1]
    Q=fmpq_mpoly_ctx.get(("q","r","t","x"),"lex")
    def fl(f):
        return Q.from_dict({e:fmpq(str(c)) for e,c in
                            sp.Poly(f,q,r,t,x,domain=sp.QQ).terms()})
    sat=fl(q*x*(x-1)*(q+r+t-1))
    eq=[]
    for expr in ([M[list(i),:].det(method="domain-ge") for i in combinations(range(6),5)]+
                 [L[i]*R[j]-L[j]*R[i] for i,j in combinations(range(3),2)]):
        f=fl(sp.cancel(expr).as_numer_denom()[0])
        if f.is_zero():continue
        while True:
            g=f.gcd(sat)
            if g.is_constant():break
            f=f/g
        eq.append(f/f.leading_coefficient())
    def pivot(i):
        U0,V0=sp.cancel(-R[i]-x*L[i]),sp.cancel(L[i])
        den=sp.lcm([U0.as_numer_denom()[1],V0.as_numer_denom()[1]],q,r,t,x)
        U,V=fl(sp.cancel(U0*den)),fl(sp.cancel(V0*den))
        h=U.gcd(V);s0=fl(q*x*(x-1))
        while True:
            g=h.gcd(s0)
            if g.is_constant():break
            U,V,h=U/g,V/g,h/g
        return U,V
    U,V=pivot(0)
    def opposite_coefficients(rows):
        C=M[list(rows),:]
        cof=[(-1)**i*C[:,[j for j in range(5) if j!=i]].det(method="domain-ge")
             for i in range(5)]
        H=(X-1)*sum(cof[i]*X**i for i in range(5))
        K=primitive(H).subs(X,1)-primitive(H)
        K4=sp.Poly(sp.Poly(sp.cancel(K/(X-1)**2),X,q,r,t,x,domain=sp.QQ)
                   .clear_denoms()[1].as_expr(),X)
        return [fl(K4.nth(i)) for i in reversed(range(5))],H,K
    kc,H,K=opposite_coefficients((0,1,2,3))
    kc_alt,_,_=opposite_coefficients((0,1,3,4))
    D5=sp.Poly(sp.jacobi(5,1,1,2*X-1),X).monic()
    D6=sp.Poly(sp.jacobi(6,1,1,2*X-1),X).monic()
    weights=[[fmpq(str(sp.Poly(X**i,X).rem(D6).rem(D5).nth(j)))
              for j in range(5)] for i in range(8)]
    def coefficients(P):
        P=sp.Poly(P,X)
        return [fl(P.nth(i)) for i in range(P.degree()+1)]
    def conv(a,b):
        out=[Q.constant(0) for _ in range(len(a)+len(b)-1)]
        for i,c in enumerate(a):
            for j,d in enumerate(b):
                out[i+j]+=c*d
        return out
    def project(c):
        return [sum((v*weights[i][j] for i,v in enumerate(c)),Q.constant(0))
                for j in range(5)]
    D=[fl(x)*U,-U-fl(x)*V,V]
    f,g=coefficients(sp.cancel(F/(X*(X-x)))),coefficients(sp.cancel(sp.diff(F,X)/X))
    A,B=conv(D,f),conv(D,g)
    cols=[project(A),project([Q.constant(0)]+A),project(B),project([Q.constant(0)]+B)]
    if not projection:return eq,U,V,kc,kc_alt,cols
    # Four-column hull pencil from the same F,H,K, with the other
    # primitive-product column homogenized by the selected center pivot.
    inv=sp.invert(D5,D6)
    WY=[]
    for i in range(13):
        P=sp.Poly(X**i,X);W=(inv*P).rem(D6);Y,e=(P-D5*W).div(D6)
        assert not e
        WY.append(([fmpq(str(W.nth(j))) for j in range(7)],
                   [fmpq(str(Y.nth(j))) for j in range(7)]))
    def trans(c,k):
        return [sum((v*WY[i][k][j] for i,v in enumerate(c)),Q.constant(0))
                for j in range(7)]
    def divide_linear(cs,a):
        out=[Q.constant(0)]*(len(cs)-1);carry=Q.constant(0)
        for i in reversed(range(1,len(cs))):
            carry=cs[i]+a*carry;out[i-1]=carry
        return out,cs[0]+a*carry
    def trimmed(W,Y):
        T=[fl(D6.as_expr().subs(X,x))*Y[i]+fl(D5.as_expr().subs(X,x))*W[i]
           for i in range(7)]
        T,e=divide_linear(T,fl(x));assert e.is_zero()
        W=W[:6]
        for a in (Q.constant(0),Q.constant(1)):
            W,_=divide_linear(W,a);T,_=divide_linear(T,a)
        return W,T
    A=conv(coefficients(F),coefficients(K))
    B=conv(D,conv(coefficients(sp.diff(F,X)),coefficients(H)))
    W0,Z0=trimmed(trans(A,0),trans(A,1))
    W1,Z1=trimmed(trans(B,0),trans(B,1))
    # Center-free split pencil: its first quadratic block must have
    # the second middle label as a root. Signed maximal minors retain
    # this homogeneous condition even if its rank drops.
    f=sp.cancel(F/(X*(X-x)));g=sp.cancel(sp.diff(F,X)/X)
    Bx=sp.cancel((D6.as_expr().subs(X,x)*D5.as_expr()-
                  D5.as_expr().subs(X,x)*D6.as_expr())/(X-x))
    polys=[f,X*f,X**2*f,-g,-X*g,-X**2*g,-D6.as_expr(),-Bx]
    A=sp.Matrix(7,8,lambda i,j:sp.Poly(polys[j],X).nth(i))
    quad=[fl((-1)**i*A[:,[j for j in range(8) if j!=i]].det(method="domain-ge"))
          for i in range(3)]
    return eq,(U,V),pivot(1),kc,kc_alt,cols,(W0,W1,Z0,Z1),quad


def singular_integer_univariate(text,variable,rational=False):
    """Read an expanded univariate coefficient polynomial from Singular."""
    import re
    from flint import fmpz_poly,fmpq_poly,fmpq
    scalar=fmpq if rational else int
    value=text.replace(" ","").replace("**","^")
    if value.startswith("(") and value.endswith(")"):value=value[1:-1]
    terms=re.findall(r"[+-]?[^+-]+",value)
    assert "".join(terms)==value and terms
    out={}
    for term in terms:
        sign=-1 if term.startswith("-") else 1
        t=term.lstrip("+-")
        if variable in t:
            head,tail=t.split(variable,1)
            coeff=scalar(head.removesuffix("*")) if head else 1
            assert not tail or tail.startswith("^")
            degree=int(tail[1:]) if tail else 1
        else:
            coeff=scalar(t);degree=0
        assert degree>=0
        out[degree]=out.get(degree,0)+sign*coeff
    return (fmpq_poly if rational else fmpz_poly)([out.get(i,0) for i in range(max(out)+1)])


def guarded_dp_multiplication(eq,variables,parameter,dimension,minpoly=None):
    """Guarded exact reduction identities in standard monomials, not full norms."""
    import os,shutil,subprocess,tempfile
    from flint import fmpz_poly
    singular=os.getenv("RK_SINGULAR") or shutil.which("Singular")
    assert singular
    script=(f"ring rr=(0,{parameter}),({','.join(variables)}),dp;option(redSB);"
            "ideal I="+",".join(map(str,eq))+";ideal G=std(I);short=0;"
            'ideal K=kbase(G);print("DIM:"+string(size(K)));'
            'for(int i=1;i<=size(K);i++){print("MON:"+string(K[i]));};'
            'matrix C=lift(I,G);matrix B[1][size(I)]=I;'
            'matrix GG[1][size(G)]=G;matrix EE=B*C-GG;'
            'int i,j;number c;poly f;int ok=1;'
            'for(j=1;j<=size(G);j++){if(EE[1,j]!=0){ok=0;};};'
            'print("LIFT:"+string(ok));'
            'for(i=1;i<=nrows(C);i++){for(j=1;j<=ncols(C);j++){'
            'f=C[i,j];while(f!=0){print("GUARD:"+string(denominator(leadcoef(f))));f=f-lead(f);};};};'
            'for(i=1;i<=size(G);i++){print("GUARD:"+string(numerator(leadcoef(G[i]))));'
            'f=G[i];while(f!=0){print("GUARD:"+string(denominator(leadcoef(f))));f=f-lead(f);};};')
    for v in variables:
        script+=(f'for(i=1;i<=size(K);i++){{f=reduce({v}*K[i],G);while(f!=0){{'
                 'poly lm=leadmonom(f);c=leadcoef(f);int good=0;'
                 f'for(j=1;j<=size(K);j++){{if(lm==K[j]){{good=1;print("M:{v}:"+string(j)+":"+string(i)+":"+'
                 'string(numerator(c))+":"+string(denominator(c)));};};'
                 'if(good==0){print("BADMON");};f=f-lead(f);};};')
    if minpoly is not None:
        # In a number field Singular prints rational-polynomial
        # representatives, not rational-function numerators/denominators.
        script=script.replace("dp;option(redSB);","dp;minpoly="+str(minpoly).replace("**","^")+";option(redSB);",1)
        script=script.replace('print("GUARD:"+string(denominator(leadcoef(f))))',
                              'print("COEFF:"+string(leadcoef(f)))')
        script=script.replace('print("GUARD:"+string(numerator(leadcoef(G[i]))))',
                              'print("LEAD:"+string(leadcoef(G[i])))')
        script=script.replace('string(numerator(c))+":"+string(denominator(c))','string(c)+":1"')
    script+="quit;"
    with tempfile.NamedTemporaryFile(mode="w",suffix=".sing") as file:
        file.write(script);file.flush()
        run=subprocess.run([singular,"-q",file.name],check=True,capture_output=True,text=True)
    lines=run.stdout.splitlines()
    assert "?" not in run.stdout and "BADMON" not in lines
    assert f"DIM:{dimension}" in lines and "LIFT:1" in lines
    mons=[l[4:] for l in lines if l.startswith("MON:")]
    assert len(mons)==len(set(mons))==dimension and "1" in mons
    read=lambda s:singular_integer_univariate(s,parameter,rational=minpoly is not None)
    guards=set(l[6:] for l in lines if l.startswith("GUARD:"))
    matrices={v:[] for v in variables}
    for l in lines:
        if l.startswith("M:"):
            _,v,i,j,a,b=l.split(":")
            matrices[v].append((int(i)-1,int(j)-1,read(a),read(b)))
            guards.add(b)
    if minpoly is not None:
        coeffs=set(l[6:] for l in lines if l.startswith("COEFF:"))|guards
        # Numerator entries also have rational coefficients.
        coeffs.update(l.split(":")[4] for l in lines if l.startswith("M:"))
        leads=set(l[5:] for l in lines if l.startswith("LEAD:"))
        return mons,[read(g) for g in coeffs],[read(g) for g in leads],matrices
    return mons,[read(g) for g in guards],matrices


def check_five_split_exceptional_middle_fibers():
    """Exclude four Jacobi quartics and a quintic by guarded finite-algebra rank."""
    from flint import fmpq,fmpq_poly,fmpz_poly,nmod_mat,nmod_poly
    from itertools import permutations
    eq,U,V,kc,kc_alt,cols=single_middle_curve_data()
    mons,guards,mats=guarded_dp_multiplication(eq,("q","r","t"),"x",46)
    p=1009;Z=fmpq_poly([0,1])
    params=[(-sp.Rational(32,3),36,-48,22,941),
            (-12,45,-66,33,177),
            (-sp.Rational(40,3),55,-88,sp.Rational(143,3),247),
            (-sp.Rational(44,3),66,-sp.Rational(572,5),sp.Rational(1001,15),263)]
    def det4(A,zero,one,mul,add):
        ans=zero
        for perm in permutations(range(4)):
            v=one
            for i,j in enumerate(perm):v=mul(v,A[i][j])
            if sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))%2:v=-v
            ans=add(ans,v)
        return ans
    for job in params+[None]:
        if job is None:
            J=[-2,45,-300,825,-990,429];xx=265
        else:
            a,b,c,d,xx=job;J=[1,a,b,c,d]
        P=sp.Poly(sum(z*X**i for i,z in enumerate(J)),X,domain=sp.QQ)
        assert P.is_irreducible
        J=fmpq_poly([fmpq(str(z)) for z in J])
        def mp(a):
            return nmod_poly([int(c)%p for c in a],p)
        assert not mp(J.numer())(xx) and int(J.denom())%p
        for g in guards:
            assert mp(g)(xx) and fmpq_poly(g).gcd(J).degree()==0
        # Actual reductions specialize, because all lift and division guards are units.
        mm={}
        for v,entries in mats.items():
            A=[[0]*46 for _ in range(46)]
            for i,j,num,den in entries:
                A[i][j]=int(mp(num)(xx))*pow(int(mp(den)(xx)),-1,p)%p
            mm[v]=nmod_mat(A,p)
        one=nmod_mat([[int(i==j) for j in range(46)] for i in range(46)],p)
        zero=nmod_mat(46,46,p)
        def red(a):
            return int(a.numerator)*pow(int(a.denominator),-1,p)%p
        def eval_poly(poly):
            terms={}
            for e,v in poly.to_dict().items():
                e0=e[:3];terms[e0]=(terms.get(e0,0)+red(v)*pow(xx,e[3],p))%p
            def horner(terms,k):
                if not terms:return zero
                if k==3:return one*next(iter(terms.values()))
                gs={}
                for e,v in terms.items():gs.setdefault(e[k],{})[e]=v
                out=zero
                for i in reversed(range(max(gs)+1)):
                    out=out*mm["qrt"[k]]
                    if i in gs:out=out+horner(gs[i],k+1)
                return out
            return horner(terms,0)
        u,v=eval_poly(U),eval_poly(V);E=zero;W=one
        for z in (kc if job is not None else kc_alt):E=E*u+eval_poly(z)*W;W=W*v
        if job is None:
            assert E.rank()==46
            print(f"Five-split Jacobi quintic, residue ({p},{xx}): full alternate-cofactor rank.")
            continue
        L=det4([[eval_poly(cols[j][i]) for j in range(4)] for i in range(4)],
               zero,one,lambda a,b:a*b,lambda a,b:a+b)
        rank=nmod_mat([[int(A[i,j]) for A in (E,L) for j in range(46)]
                       for i in range(46)],p).rank()
        assert rank==45
        # An exact known evaluation annihilates these same reductions.
        q0=(Z*fmpq(str(d)))%J;r0=(Z*(fmpq_poly([fmpq(str(c))])+q0))%J
        t0=(Z*(fmpq_poly([fmpq(str(b))])+r0))%J
        # F/x has precisely the exceptional normalized coefficients.
        assert (1+Z*(fmpq_poly([fmpq(str(a))])+t0))%J==0
        vals=[q0,r0,t0,Z]
        def ev(poly):
            out=fmpq_poly()
            for e,z in poly.to_dict().items():
                v=fmpq_poly([z])
                for w,i in zip(vals,e):v=(v*w**i)%J
                out=(out+v)%J
            return out
        assert all(not ev(z) for z in eq)
        u,v=ev(U),ev(V);E=fmpq_poly();W=fmpq_poly([1])
        for z in kc:E=(E*u+ev(z)*W)%J;W=(W*v)%J
        L=det4([[ev(cols[j][i]) for j in range(4)] for i in range(4)],
               fmpq_poly(),fmpq_poly([1]),lambda a,b:(a*b)%J,lambda a,b:(a+b)%J)
        assert not E and not L
        F=X**2+a*X**3+b*X**4+c*X**5+d*X**6
        assert distinct_middle_joint_moment_matrix(F).rank()<4
        print(f"Five-split Jacobi quartic d={d}, residue ({p},{xx}): unique deficient model.")


def check_distinct_middle_both_proper_opposite_derivatives():
    """The two opposite endpoint derivatives cannot both vanish."""
    z,a,b,d=sp.symbols("z a b d")
    F=X**2+a*X**3+b*X**4-(2+3*a+4*b+6*d)*X**5/5+d*X**6
    assert sp.diff(F,X).subs(X,1)==0
    # H(0)=0 removes its constant quartic coordinate.
    M=distinct_middle_joint_moment_matrix(F)[:,1:]
    eq=[M[list(i),:].det(method="domain-ge")
        for i in combinations(range(6),4)]
    G=sp.groebner(eq+[1-z*d],z,a,b,d,domain=sp.QQ,order="grevlex")
    assert G.is_zero_dimensional
    L=G.fglm("lex")
    assert len(L.polys)==4
    q=sp.Poly(L.exprs[-1],d,domain=sp.QQ)
    assert q.degree()==20 and q.is_irreducible
    prime,dd=1013,634
    def coefficients(vals,d):
        a,b=vals
        return a,b,(-(2+3*a+4*b+6*d)*pow(5,-1,prime))%prime
    FF,GG,H,K,D,D5,D6=proper_scalar_good_residue(L,prime,dd,coefficients)
    assert int(GG(1))==0 and int(H(0))==0
    # With both opposite endpoint values nonzero, the corrections are
    # either both zero or both fixed. The zero-value cases were excluded.
    R=FF-int(FF(1))*pow(int(D6(1)),-1,prime)*D6
    T=K-int(K(0))*pow(int(D6(0)),-1,prime)*D6
    for product in (FF*K,R*T):
        assert proper_scalar_hull_rank_mod(
            [product,-D*GG*H],D5,D6,D,prime)==(5,5)
    print("Both proper, two opposite derivatives zero: irreducible "
          "degree 20, residue (1013,634), both hull ranks 5/5.")


if __name__ == "__main__":
    from sys import argv
    check()
    check_endpoint_normalization()
    check_endpoint_curve()
    check_jacobi_hull()
    check_two_split_single_complete()
    check_end_center_binomials()
    check_proper_center_zero_axis()
    check_symmetric_split()
    if "--asymmetric-center" in argv:
        check_asymmetric_center()
        check_affine_b_census()
    if "--joint-moments" in argv:
        check_double_anchored_joint_moments()
        check_one_split_endpoint_joint_moments()
        check_correct_coprime_center_finiteness()
    if "--coprime-center" in argv:
        check_correct_coprime_center_exclusion()
    if "--shared-special-centers" in argv:
        for mode in ("left","center"):
            check_correct_shared_special_center_exclusions(mode)
    if "--shared-generic-center" in argv:
        check_shared_generic_center_finiteness()
        check_shared_generic_center_finiteness(pow(2,-1,1009))
    if "--distinct-middle" in argv:
        check_proper_hull_endpoint_functionals()
        check_distinct_center_one_pure_complete_origin()
        check_distinct_center_one_pure_split_origin()
        check_distinct_middle_literal_endpoints()
        check_distinct_middle_single_literal_monomial()
        check_distinct_middle_single_literal_short_models()
        check_distinct_middle_single_literal_long_models()
        check_distinct_middle_both_proper_monomial()
        check_distinct_middle_both_proper_primitive_rank()
        check_distinct_middle_both_proper_moment_rank()
        check_distinct_middle_both_proper_zero_endpoint_values()
        check_distinct_middle_both_proper_single_zero_exceptional()
        check_distinct_middle_both_proper_single_zero_both_left()
        check_distinct_middle_both_proper_single_zero_one_left()
        center_factors=check_distinct_middle_both_proper_single_zero_pivot()
        moment_factors=check_distinct_middle_both_proper_single_zero_moment_pivot()
        check_distinct_middle_both_proper_single_zero_both_right(center_factors,moment_factors)
        check_distinct_middle_both_proper_opposite_derivatives()
        center=check_distinct_middle_both_proper_single_zero_pivot(derivative=True)
        moment=check_distinct_middle_both_proper_single_zero_moment_pivot(derivative=True)
        check_distinct_middle_both_proper_single_zero_both_right(center,moment,derivative=True)
        check_distinct_middle_both_proper_repeated_root_jacobi()
        small_norm=check_distinct_middle_both_proper_repeated_root_one_left()
        check_distinct_middle_both_proper_repeated_root_both_right(small_norm)
    if "--five-split-exceptional" in argv:
        check_five_split_exceptional_middle_fibers()
    if "--quadratic-curve" in argv:
        check_quadratic_b_curve()
        check_two_split_both_endpoints()
