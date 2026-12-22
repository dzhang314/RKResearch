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
    rows = [[B[i], B[i-1] if i else pu(0), W[i]] for i in range(4)]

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


if __name__ == "__main__":
    check()
    check_jacobi_hull()
