"""Exact ordered-cubic fibre test for the binary fifth-grade prefix."""
from itertools import permutations
from sympy import Matrix, Poly, expand, groebner, symbols

X, S, R = symbols("X S R")
D5 = 132*X**5-330*X**4+300*X**3-120*X**2+20*X-1


def check(prime):
    def px(z):
        return Poly(z, X, modulus=prime)

    def ps(z):
        return Poly(z, S, modulus=prime)

    def I(z, x):
        return sum(c*pow(j[0]+1, -1, prime)*pow(x, j[0]+1, prime)
                   for j, c in Poly(z, X).terms())

    roots = [a for a in range(1, prime) if not px(D5).eval(a)]
    assert len(roots) == px(D5).degree() == 5 and 1 not in roots
    pm, pn = 1, 1
    for a, e in permutations(roots, 2):
        t = a*pow(2, -1, prime) % prime
        P = px(1)
        for b in roots:
            if b not in [a, e]:
                P *= px(X-b)
        Q = px(X*(X-a)*(X-e))
        F = P*Q
        fa, fe = I(F.as_expr(), a), I(F.as_expr(), e)
        M = Matrix([[I(X**(k+1)*(X-e), z) % prime for k in range(4)]
                    for z in [e, a]]
                   + [[(fe*I(Q.as_expr()*X**k, a)-fa*I(Q.as_expr()*X**k, e))
                       % prime for k in range(4)]])
        co = [(-1)**k*int(M[:, [j for j in range(4) if j != k]].det()) % prime
              for k in range(4)]
        assert any(co)
        pm = pm*next(c for c in co if c) % prime
        E = px(X*(X-e)*sum(c*X**i for i, c in enumerate(co)))
        B = -3*E.eval(a)*pow(4, -1, prime) % prime
        y = X*pow(t, -1, prime)
        W = y**2*(y-1)*(3*y-7)*pow(3, -1, prime)
        values = [-P.eval(a)*pow(4, -1, prime), P.eval(a),
                  P.as_expr().subs(X,S), P.as_expr().subs(X,R)]
        last = [E.eval(t), E.eval(a), (E.as_expr()-B*W).subs(X,S),
                (E.as_expr()-B*W).subs(X,R)]
        C = 4*t**3*P+P.eval(a)*px(X**2*(a-X))
        assert C.degree() == 3
        C = C.monic()
        c = C.as_expr().subs(X,S)
        z1, z0 = C.nth(2)+S, C.nth(1)+C.nth(2)*S+S**2
        algebra = groebner([c, R**2+z1*R+z0], R, S, modulus=prime)
        assert [str(f.LM(order=algebra.order)) for f in algebra.polys] == [
            "R**2*S**0", "R**0*S**3"
        ]

        def red(v):
            return algebra.reduce(expand(v))[1]

        cut = Matrix([[red(w*x**k) for k in range(3)]+[red(g)]
                      for x, w, g in zip([t, a, S, R], values, last)])
        rr = Poly(red(cut.det()), R)
        assert rr.degree() <= 1
        U, V = rr.nth(0), rr.nth(1)
        norm = ps(U**2-z1*U*V+z0*V**2).rem(ps(c))
        check_norm = int(ps(c).resultant(norm)) % prime
        assert check_norm, (prime, a, e)
        pn = pn*check_norm % prime
    print(prime, pm, pn)


if __name__ == "__main__":
    for p in (1373, 491):
        check(p)
