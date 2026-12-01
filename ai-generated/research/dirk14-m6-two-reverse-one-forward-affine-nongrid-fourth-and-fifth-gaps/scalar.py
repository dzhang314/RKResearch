#!/usr/bin/env python3
"""Scalar norm replay of two true compensated reverse prefix tests."""
from itertools import permutations
from math import isqrt
from sys import argv

D = [1, -27, 225, -825, 1485, -1287, 429]
assert len(argv) == 2 and argv[1] in ("stdlib", "both")
if argv[1] == "both":
    from flint import fmpz_mod_poly_ctx

for prime in (1237, 202751, 202987):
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
    def det3(A):
        acc = []
        for j in range(3):
            k, l = (j+1) % 3, (j+2) % 3
            acc = add(acc, mul(A[0][j],
                               sub(mul(A[1][k], A[2][l]), mul(A[1][l], A[2][k]))))
        return acc
    def evaluate(u, v, d, t, mark_first):
        a, b, z = (t, const(u), const(v)) if mark_first else (const(u), const(v), t)
        p3 = hull([], a, b)
        p4 = hull([], const(u), const(v), t)
        p5 = hull([], const(u), const(v), t, const(d))
        ph = lambda x: evalvec(integrate(p3), x)
        jxp3 = lambda x: evalvec(integrate([[]]+p3), x)
        p = lambda x: evalvec(integrate(p4), x)
        q = lambda x: evalvec(integrate([[]]+p4), x)
        b5 = lambda x: evalvec(integrate(p5), x)
        pu, pv, pd = [ph(x) for x in (u, v, d)]
        A = scale(mul(pu, pv), v-u)
        L = add(scale(mul(pv, jxp3(u)), v-d), scale(mul(pu, jxp3(v)), d-u))
        xL = sub(scale(A, d), L)
        Lz = sub(L, mul(z, A))
        r0, r1 = pd, evalvec(p4, d)
        W0 = sub(mul(A, sub(scale(pd, d), jxp3(d))), mul(r0, xL))
        W1 = sub(sub(mul(A, p(d)), mul(r0, Lz)), mul(r1, xL))
        W2 = scale(mul(r1, Lz), -1)
        ut, vt, dt = [sub(const(x), t) for x in (u, v, d)]
        E = prod(A, ut, vt)
        B = add(scale(prod(pv, vt, b5(u)), v-d), scale(prod(pu, ut, b5(v)), d-u))
        V0 = sub(mul(E, b5(d)), prod(dt, B, r0))
        V1 = scale(prod(dt, B, r1), -1)
        k_resultant = add(sub(prod(W2, V0, V0), prod(W1, V0, V1)), prod(W0, V1, V1))
        fourth = det3([[p(x), scale(p(x), x), q(x)] for x in (u, v, d)])
        return mul(pu, pv), mul(p(u), p(v)), fourth, k_resultant
    def norm(P, Q):
        # Q is a literal monic quadratic. This does not assume deg P is preserved.
        c, b, one = Q
        assert one == 1
        u, v = 0, 0
        for a in P[::-1]:
            u, v = (a-c*v) % prime, (u-b*v) % prime
        return (u*(u-b*v)+c*v*v) % prime

    if argv[1] == "both":
        C = fmpz_mod_poly_ctx(prime)
        T = C([0, 1])
        def independ(u, v, d, t, mark_first):
            # Independent formulas: linear-in-t elementary symmetric primitive
            # coefficients, plus the signed quartic/fifth cancellations.
            a, b, z = (t, u, v) if mark_first else (u, v, t)
            s1, s2, s3 = u+v+t, u*v+t*(u+v), u*v*t
            iv = inverse
            def P3(x):
                return x**4*iv(4)-(a+b)*x**3*iv(3)+a*b*x*x*iv(2)
            def Jx3(x):
                return x**5*iv(5)-(a+b)*x**4*iv(4)+a*b*x**3*iv(3)
            def P4(x):
                return x**5*iv(5)-s1*x**4*iv(4)+s2*x**3*iv(3)-s3*x*x*iv(2)
            def Jx4(x):
                return x**6*iv(6)-s1*x**5*iv(5)+s2*x**4*iv(4)-s3*x**3*iv(3)
            P5 = lambda x: Jx4(x)-d*P4(x)
            pu, pv, pd = map(P3, (u, v, d))
            p, q, r = map(P4, (u, v, d))
            pp, qq, rr = map(Jx4, (u, v, d))
            fourth = (v-u)*p*q*rr + (d-v)*q*r*pp + (u-d)*p*r*qq
            A = (v-u)*pu*pv
            L = (v-d)*pv*Jx3(u)+(d-u)*pu*Jx3(v)
            h = d*(d-u)*(d-v)*(d-t)
            # W0's d*pd cancels algebraically before multiplication.
            W0 = pd*L-A*Jx3(d)
            W1 = A*r-pd*(L-z*A)-h*(d*A-L)
            W2 = h*(z*A-L)
            E = A*(u-t)*(v-t)
            F = (d-t)*((v-d)*pv*(v-t)*P5(u)+(d-u)*pu*(u-t)*P5(v))
            V0, V1 = E*P5(d)-F*pd, -F*h
            return pu*pv, p*q, fourth, W2*V0**2-W1*V0*V1+W0*V1**2

    checks = [[1]*4, [1]*4]
    count = 0
    for u, v, d in permutations(grid, 3):
        leading = (u+v) % prime
        H = (u*u+v*v-4*u*v) % prime
        assert leading != 0 and H != 0
        Q = [v*u*u*inverse(leading) % prime, (u*u-4*u*v)*inverse(leading) % prime, 1]
        t = -u*v*(u+v)*inverse(H) % prime
        for mode, t_vec in enumerate(([0, 1], const(t))):
            P = evaluate(u, v, d, t_vec, mode == 0)
            for j, a in enumerate(P):
                n = norm(a, Q) if mode == 0 else value(a, 0)
                assert n != 0, (prime, u, v, d, mode, j)
                checks[mode][j] = checks[mode][j]*n % prime
            if argv[1] == "both":
                other = independ(u, v, d, T if mode == 0 else C([t]), mode == 0)
                for a, b0 in zip(P, other):
                    b0 = C(b0)
                    assert C(a) == b0
                    if mode == 0:
                        assert C(Q).gcd(b0).is_one()
                        assert int(C(Q).resultant(b0)) == norm(a, Q)
                    else:
                        assert b0 != C([]) and b0.degree() == 0
        count += 1
    assert count == 210
    print(prime, "210 first/second and 210 third", *checks)
