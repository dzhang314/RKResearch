#!/usr/bin/env python3
"""Exact fixed-root fibre test for constant-R coupled ERK12, first positive honest13."""

from flint import nmod_mat, nmod_poly
from sympy import Poly, div, groebner, symbols, integrate


PRIMES = (181, 479, 1013, 1549)
D_COEFFS = (-1, 20, -120, 300, -330, 132)
X0, C, V = symbols("X c v")


def one_prime(p, trace=False):
    def poly(a):
        return nmod_poly(a, p)

    X = poly([0, 1])

    def J(P):
        return poly([0] + [int(a)*pow(j+1, -1, p) % p for j, a in enumerate(P.coeffs())])

    def hull(zs):
        H = poly([1])
        for z in zs:
            H *= X-z
        return H

    def interp(zs, values):
        Q = poly([])
        for z, y in zip(zs, values):
            z_hull = hull(t for t in zs if t != z)
            Q += z_hull * (int(y) * pow(int(z_hull(z)), -1, p) % p)
        return Q

    def lift(P, arg):
        return sum(int(a)*arg**j for j, a in enumerate(P.coeffs()))

    D = poly(list(D_COEFFS))
    F = X*D
    f = J(F)
    assert int(f(1)) == pow(42, -1, p)
    roots = sorted(a for a in range(p) if not D(a))
    assert len(roots) == D.degree() == 5 and all(D.derivative()(a) for a in roots)
    assert set(roots).isdisjoint({0, 1})
    assert all(F.derivative()(a) and f(a) for a in roots)
    P0 = (X-1)*F
    lam = {}
    for a in roots:
        L, r = divmod(P0, X-a)
        assert not r
        lam[a] = L * pow(int(L(a)), -1, p)
    omega = {a: J(lam[a])(1) for a in roots}
    assert all(omega.values())

    product = 1
    pole_product = 1
    fixed_mix_product = 1
    for x in roots:
        zs = [z for z in roots if z != x]
        P = hull(zs)
        one = J(lam[x])
        two = J(one)
        U1 = one - f*(one(x)/f(x))
        D2 = two - f*(two(x)/f(x))
        assert all(U1(z) for z in zs)
        C3 = interp(zs, [f(z)*(z-x)/U1(z) for z in zs])
        D3 = interp(zs, [D2(z)/U1(z) for z in zs])
        assert C3.degree() == 3
        fixed_mix_product = fixed_mix_product*int(C3[3]) % p
        # The characteristic-zero proof is the exact integration-by-parts
        # identity in the README, with exact Jacobi division checked below.
        assert D3-C3*(D3[3]/C3[3]) == X-x

        L3 = interp(zs, [1/(omega[z]*P.derivative()(z)*U1(z)) for z in zs])
        assert L3(x) and P(x)
        pole_product = pole_product*int(L3(x))*int(P(x)) % p
        tail = P - L3*(P(x)/L3(x))
        K3, rem = divmod(tail, X-x)
        assert K3.degree() == 3 and K3[3] == 1 and not rem
        # Divided difference in the later two distinct actual roots.
        K2 = V**2+(C+int(K3[2]))*V+C**2+C*int(K3[2])+int(K3[1])
        B = groebner([K2, lift(K3, C)], V, C, modulus=p)
        assert [g.LM(order=B.order).exponents for g in B.polys] == [(2,0), (0,3)]
        mons=[(i,j) for i in range(2) for j in range(3)]
        raw = (1-C)**2*(2*(1-C)-3*(1-V))*lift(P,V)+(1-V)**3*lift(P,C)
        gate, r = div(raw, V-C, V)
        assert r == 0
        cols = []
        for i,j in mons:
            _, rem = B.reduce(Poly(gate*V**i*C**j, V,C,modulus=p).as_expr())
            cc = Poly(rem,V,C,modulus=p)
            cols.append([int(cc.coeff_monomial(V**a*C**b)) % p for a,b in mons])
        det = int(nmod_mat(cols,p).det())
        if trace:
            print("x", x, "late cubic", K3, "det", det, flush=True)
        assert det
        product = product*det % p
    return product, fixed_mix_product, pole_product


def exact_jacobi():
    D = Poly(sum(d*X0**j for j,d in enumerate(D_COEFFS)), X0)
    F = X0*D.as_expr()
    f = integrate(F,X0)
    advanced = integrate(X0*F,X0)
    q, r = div(20*advanced-(21*X0-1)*f, D.as_expr(), X0)
    assert r == 0 and q != 0


if __name__ == "__main__":
    exact_jacobi()
    for p in PRIMES:
        print(p, one_prime(p, trace=True))
