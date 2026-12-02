#!/usr/bin/env python3
"""Alternate exact backend: FLINT multivariate resultant and literal clearing."""
from itertools import combinations
from math import factorial, prod
from flint import fmpz_mod_mpoly_ctx, fmpz_mod_poly_ctx
from replay import setup, tables, ROOTS, EXPECTED


def form_m(m, weight):
    return {r: sum(m[j] * row[j] for j in range(1, 6)) for r, row in weight.items()}


def form_f(B, A, S, p5):
    return sum(B.inv(720) * p5[j] * factorial(j) * A**(j-1)
               * prod(1-k*S for k in range(j+1, 7)) for j in range(1, 7))


def moment_norm(A, S):
    return [0]+[factorial(j)*A**(j-1)*prod(1-k*S for k in range(j+1, 6))
                for j in range(1, 6)]


def dn(rho, a, b):
    va = a**3*(a-2*b)*rho[a]
    vb = b**3*(2*a-b)*rho[b]
    return va+vb, b*va+a*vb


def as_univariate(f, C, max_d):
    out = [0]*(max_d+1)
    assert not f.is_zero(), "zero resultant"
    for (i, j), a in f.to_dict().items():
        assert not i and 0 <= j <= max_d
        out[j] = int(a)
    return C(out)


def run(p):
    B, R, beta = setup(p)
    C = fmpz_mod_poly_ctx(p)
    U = fmpz_mod_mpoly_ctx.get(("A", "S"), p, "lex")
    A, S = U.gens()
    x = C.gen()
    lin = prod((x-pow(j, -1, p))**(j-1) for j in range(2, 6))
    cubic = lin**3
    products, counts = [1]*6, [0, 0, 0]
    for z in R:
        for e in (r for r in R if r != z):
            X, V, p5, weight, four, clean = tables(B, R, beta, z, e)
            f = form_f(B, A, S, p5)
            rho = form_m(moment_norm(A, S), weight)
            for a, b in combinations(V, 2):
                d, n = dn(rho, a, b)
                def ell(r):
                    return n-d*r
                t = sum(sum(four[s][r]*rho[r] for r in V)*ell(s)*
                        prod(rho[x] for x in V if x != s) for s in V)
                k = sum(clean[r]*ell(r)*prod(rho[x] for x in X if x != r) for r in X)
                t, tr = divmod(t, rho[a]*rho[b])
                k, kr = divmod(k, rho[a]*rho[b])
                assert tr.is_zero() and kr.is_zero()
                h = (A+e*S)*k

                rt, tr = divmod(as_univariate(f.resultant(t, 0), C, 53), cubic)
                rh, hr = divmod(as_univariate(f.resultant(h, 0), C, 54), cubic)
                rd, dr = divmod(as_univariate(f.resultant(d, 0), C, 17), lin)
                assert tr.is_zero() and hr.is_zero() and dr.is_zero()
                assert (rt.degree(), rh.degree(), rd.degree()) == (23, 24, 7)
                assert rt.gcd(rh).degree() == 19
                q = int(rh.resultant(rd))
                assert q
                for i, v in enumerate((int(rt.leading_coefficient()), int(rh.leading_coefficient()),
                                       int(rd.leading_coefficient()), q)):
                    products[i] = products[i]*v % p
                counts[0] += 1

                for j in range(2, 7):
                    s = B.inv(j)
                    if j <= 5:
                        fj, rem = divmod(form_f(B, x, s, p5), x**(j-1))
                        assert rem.is_zero() and fj.degree() == 6-j and int(fj[0])
                        dd, _ = dn(form_m(moment_norm(x, s), weight), a, b)
                        t = int(fj.resultant(dd))
                        assert t
                        products[4] = products[4]*t % p
                        counts[1] += 1
                    m0 = [0]*7
                    m0[1], m0[j] = p5[j], -p5[1]
                    dd, _ = dn(form_m(m0, weight), a, b)
                    assert dd % p
                    products[5] = products[5]*dd % p
                    counts[2] += 1
    assert counts == [180, 720, 900]
    assert products == EXPECTED[p]
    print(p, "independent multivariate FLINT", counts, products, flush=True)


if __name__ == "__main__":
    for prime in ROOTS:
        run(prime)
