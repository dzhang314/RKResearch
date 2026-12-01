#!/usr/bin/env python3
"""Reverse fifth-pivot scalar norm, including every interposed pure head."""
from itertools import permutations
from math import isqrt
from sys import argv

D = [1, -27, 225, -825, 1485, -1287, 429]
assert len(argv) == 2 and argv[1] in ("stdlib", "both")
if argv[1] == "both":
    from flint import fmpz_mod_poly_ctx

for prime in (202751, 202987):
    assert prime > 7 and 429 % prime != 0
    assert all(prime % j != 0 for j in range(2, isqrt(prime) + 1))
    def value(P, x):
        v = 0
        for a in P[::-1]:
            v = (v*x + a) % prime
        return v
    grid = [x for x in range(prime) if value(D, x) == 0]
    assert len(grid) == 6 and 0 not in grid and 1 not in grid
    grid.append(1)
    def inverse(x):
        return pow(x, -1, prime)
    def trim(P):
        while P and not P[-1]:
            P.pop()
        return P
    def const(x):
        return trim([x % prime])
    def add(A, B):
        return trim([((A[i] if i < len(A) else 0) +
                      (B[i] if i < len(B) else 0)) % prime
                     for i in range(max(len(A), len(B)))])
    def scale(A, x):
        return trim([a*x % prime for a in A])
    def sub(A, B):
        return add(A, scale(B, -1))
    def mul(A, B):
        if not A or not B:
            return []
        C = [0]*(len(A)+len(B)-1)
        for i, a in enumerate(A):
            for j, b in enumerate(B):
                C[i+j] = (C[i+j]+a*b) % prime
        return trim(C)
    def prod(*A):
        P = [1]
        for a in A:
            P = mul(P, a)
        return P
    def integrate(P):
        # P is in the primitive variable; its coefficients are polynomials in the mark t.
        return [[]] + [scale(a, inverse(j+1)) for j, a in enumerate(P)]
    def evalvec(P, x):
        out = []
        for a in P[::-1]:
            out = add(scale(out, x), a)
        return out
    def hull(*marks):
        P = [[1]]
        for a in marks:
            Q = [[] for _ in range(len(P)+1)]
            for j, b in enumerate(P):
                Q[j] = sub(Q[j], mul(a, b))
                Q[j+1] = add(Q[j+1], b)
            P = Q
        return P
    def norm(P, Q):
        # Q is a literal monic quadratic. This does not assume deg P is preserved.
        c, b, one = Q
        assert one == 1
        u, v = 0, 0
        for a in P[::-1]:
            u, v = (a-c*v) % prime, (u-b*v) % prime
        return (u*(u-b*v)+c*v*v) % prime

    def product(values):
        P = [1]
        for a in values:
            P = mul(P, a)
        return P
    def evaluate(u, v, d, n, t, mark_first):
        a, b, z = (t, const(u), const(v)) if mark_first else (const(u), const(v), t)
        p3 = hull([], a, b)
        p4 = hull([], const(u), const(v), t)
        p5 = hull([], const(u), const(v), t, const(d))
        ph = lambda x: evalvec(integrate(p3), x)
        jxp3 = lambda x: evalvec(integrate([[]]+p3), x)
        p = lambda x: evalvec(integrate(p4), x)
        b5 = lambda x: evalvec(integrate(p5), x)
        b6 = lambda x: evalvec(integrate([[]]+p5), x)
        pu, pv, pd = [ph(x) for x in (u, v, d)]
        A = scale(mul(pu, pv), v-u)
        L = add(scale(mul(pv, jxp3(u)), v-d), scale(mul(pu, jxp3(v)), d-u))
        xL = sub(scale(A, d), L)
        Lz = sub(L, mul(z, A))
        r0, r1 = pd, evalvec(p4, d)
        jphd = sub(scale(pd, d), jxp3(d))
        W0 = sub(mul(A, jphd), mul(r0, xL))
        W1 = sub(sub(mul(A, p(d)), mul(r0, Lz)), mul(r1, xL))
        W2 = scale(mul(r1, Lz), -1)
        zero_r4 = sub(mul(r1, jphd), mul(r0, p(d)))

        nodes = (u, v, d, n)
        pv5 = [b5(x) for x in nodes]
        cof = []
        for i, x in enumerate(nodes):
            den = 1
            for j, y in enumerate(nodes):
                if i != j:
                    den = den*(x-y) % prime
            assert den != 0
            cof.append(scale(product([b6(x)]+[v0 for j, v0 in enumerate(pv5) if i != j]),
                             inverse(den)))
        Q0, Q1 = [], []
        for x, alpha in zip(nodes, cof):
            Q0, Q1 = add(Q0, alpha), add(Q1, scale(alpha, x))
        fu, fv, fd = [sub(Q1, scale(Q0, x)) for x in (u, v, d)]
        E = prod(A, fu, fv)
        S = mul(fd, add(scale(prod(pv, fv, pv5[0]), v-d),
                        scale(prod(pu, fu, pv5[1]), d-u)))
        V0, V1 = sub(mul(E, pv5[2]), mul(S, r0)), scale(mul(S, r1), -1)
        res = add(sub(prod(W2, V0, V0), prod(W1, V0, V1)), prod(W0, V1, V1))
        return zero_r4, product(pv5), res

    if argv[1] == "both":
        C = fmpz_mod_poly_ctx(prime)
        T = C([0, 1])
        def independent(u, v, d, n, t, mark_first):
            a, b, z = (t, u, v) if mark_first else (u, v, t)
            s1, s2, s3 = u+v+t, u*v+t*(u+v), u*v*t
            iv = inverse
            def phi(x):
                return x**4*iv(4)-(a+b)*x**3*iv(3)+a*b*x*x*iv(2)
            def U(x):
                return x**5*iv(5)-(a+b)*x**4*iv(4)+a*b*x**3*iv(3)
            def P4(x):
                return x**5*iv(5)-s1*x**4*iv(4)+s2*x**3*iv(3)-s3*x*x*iv(2)
            def P5(x):
                return (x**6*iv(6)-(s1+d)*x**5*iv(5)+(s2+d*s1)*x**4*iv(4)
                        -(s3+d*s2)*x**3*iv(3)+d*s3*x*x*iv(2))
            def B6(x):
                return (x**7*iv(7)-(s1+d)*x**6*iv(6)+(s2+d*s1)*x**5*iv(5)
                        -(s3+d*s2)*x**4*iv(4)+d*s3*x**3*iv(3))
            pu, pv, pd = [phi(x) for x in (u, v, d)]
            H = d*(d-u)*(d-v)*(d-t)
            j0 = d*pd-U(d)
            W0 = pd*((v-d)*pv*U(u)+(d-u)*pu*U(v))-(v-u)*pu*pv*U(d)
            A = (v-u)*pu*pv
            L = (v-d)*pv*U(u)+(d-u)*pu*U(v)
            W1 = A*P4(d)-pd*(L-z*A)-H*(d*A-L)
            W2 = H*(z*A-L)
            nodes = (u, v, d, n)
            P = [P5(x) for x in nodes]
            # Form the affine polynomial F directly as a sum of affine terms.
            def F(s):
                R = C([])
                for i, x in enumerate(nodes):
                    J = B6(x)*(x-s)
                    for j, y in enumerate(nodes):
                        if i != j:
                            J *= P[j]*iv((x-y) % prime)
                    R += J
                return R
            fu, fv, fd = [F(x) for x in (u, v, d)]
            V = fd*((v-d)*pv*fv*P[0]+(d-u)*pu*fu*P[1])
            B = A*fu*fv*P[2]
            lin = [B-V*pd,-V*H]
            # The padded binary resultant, with the expected sign fixed.
            result = W0*lin[1]**2-W1*lin[0]*lin[1]+W2*lin[0]**2
            return H*j0-pd*P4(d), P[0]*P[1]*P[2]*P[3], result

    counts = [[1]*3, [1]*3]
    checked = 0
    for u, v, d, n in permutations(grid, 4):
        leading, H = (u+v) % prime, (u*u+v*v-4*u*v) % prime
        assert leading != 0 and H != 0
        Q = [v*u*u*inverse(leading) % prime, (u*u-4*u*v)*inverse(leading) % prime, 1]
        t = -u*v*(u+v)*inverse(H) % prime
        for mode, t_vec in enumerate(([0, 1], const(t))):
            P = evaluate(u, v, d, n, t_vec, mode == 0)
            for j, a in enumerate(P):
                norm0 = norm(a, Q) if mode == 0 else value(a, 0)
                assert norm0 != 0, (prime, u, v, d, n, mode, j)
                counts[mode][j] = counts[mode][j]*norm0 % prime
            if argv[1] == "both":
                other = independent(u, v, d, n, T if mode == 0 else C([t]), mode == 0)
                for a, b0 in zip(P, other):
                    b0 = C(b0)
                    assert C(a) == b0
                    if mode == 0:
                        assert C(Q).gcd(b0).is_one()
                        assert int(C(Q).resultant(b0)) == norm(a, Q)
                    else:
                        assert b0 != C([]) and b0.degree() == 0
        checked += 1
    assert checked == 840
    print(prime, "840 first/second and 840 third", *counts)
