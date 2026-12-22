"""Exact candidate generation for the misplaced-endpoint primitive equation."""
from itertools import combinations
import sympy as sp

X, u = sp.symbols("X u")


def primitive(f):
    F = sp.integrate(f, X)
    return F - F.subs(X, 0)


def pencil(M, S):
    """Return W0,B0 from S, assuming M is squarefree, monic of degree 3."""
    M, S = sp.Poly(M, X), sp.Poly(S, X)
    assert M.degree() == 3 and M.LC() == 1 and M.eval(0) == S.eval(0) == 0
    assert sp.gcd(M, M.diff()).degree() == 0 and S.degree() <= 6
    # This is interpolation modulo M without explicitly computing its roots.
    W0 = (-S.diff() * sp.invert(M.diff(), M)).rem(M)
    B0 = (S.diff() + M.diff() * W0).exquo(M) + W0.diff()
    return W0.as_expr(), B0.as_expr()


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
        T = sp.Matrix(4, 3, lambda i, j: [B, X*B, W][j].expand().coeff(X, i))
        minors = [T.extract(rows, range(3)).det() for rows in combinations(range(4), 3)]
        g = sp.Poly(sp.gcd_list(minors), u)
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


if __name__ == "__main__":
    check()
