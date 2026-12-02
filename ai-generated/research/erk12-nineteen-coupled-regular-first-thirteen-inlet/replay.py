"""The two fixed early-inlet tests for first honest13, with no varying pole."""
from flint import nmod_poly

D_COEFFS = (-1, 20, -120, 300, -330, 132)
PRIMES = (181, 479, 1013, 1549)


def run(p):
    poly = lambda coeffs: nmod_poly(coeffs, p)
    X = poly([0, 1])

    def J(A):
        return poly([0] + [int(a) * pow(j+1, -1, p) % p for j, a in enumerate(A.coeffs())])

    D = poly(list(D_COEFFS))
    F = X * D
    f = J(F)
    base = (X-1) * F
    roots = sorted(x for x in range(p) if not D(x))
    assert len(roots) == D.degree() == 5
    assert {0, 1}.isdisjoint(roots)
    assert all(D.derivative()(x) and f(x) for x in roots)

    mix_prod = cubic_prod = primitive_prod = 1
    for x in roots:
        zs = [z for z in roots if z != x]
        P, rem = divmod(D, X-x)
        assert not rem
        P *= pow(132, -1, p)
        H, rem = divmod(base, X-x)
        assert not rem and H(x)
        card = H * pow(int(H(x)), -1, p)
        U1 = J(card) - f * (J(card)(x)/f(x))
        prim = J(X*P)(x)
        assert prim and all(U1(z) for z in zs)
        primitive_prod = primitive_prod*int(prim) % p

        C0, C1, W = (poly([]) for _ in range(3))
        for z in zs:
            q, r = divmod(P, X-z)
            dp = P.derivative()(z)
            assert not r and dp
            L = q * pow(int(dp), -1, p)
            C0 += L * (f(z)/U1(z))
            C1 += L * (z*f(z)/U1(z))
            W += L * (U1(z)/(z*z*dp))
        mix = C0[3]*C1[2]-C0[2]*C1[3]
        cubic = W[3]
        assert mix and cubic
        mix_prod = mix_prod*int(mix) % p
        cubic_prod = cubic_prod*int(cubic) % p
    return mix_prod, cubic_prod, primitive_prod


if __name__ == "__main__":
    for p in PRIMES:
        print(p, run(p))
