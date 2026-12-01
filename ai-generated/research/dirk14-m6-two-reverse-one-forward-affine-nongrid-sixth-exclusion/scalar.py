#!/usr/bin/env python3
"""Exact degree guard and root-complete verification of the two sixth gates."""
from collections import Counter
from itertools import permutations
from math import isqrt
from sys import argv

from flint import fq_default_poly_ctx, fmpz_mod_poly_ctx

D = [1, -27, 225, -825, 1485, -1287, 429]
MODULI = {202751: [9,1,0,0,0,0,0,0,1], 202987: [1,0,0,1,0,0,0,0,1]}
assert len(argv) == 3 and argv[1] in ("gap", "end", "both") and argv[2] in ("fast", "direct")
do_gap, do_end, direct = argv[1] != "end", argv[1] != "gap", argv[2] == "direct"

for p, modulus in MODULI.items():
    assert p > 7 and 429 % p != 0 and all(p % i != 0 for i in range(2, isqrt(p)+1))
    G = fmpz_mod_poly_ctx(p)
    roots = G(D).roots()
    assert len(roots) == 6 and all(m == 1 for _, m in roots)
    grid = sorted(int(a) for a, _ in roots)
    assert 0 not in grid and 1 not in grid
    if direct:
        def value(q):
            a = 0
            for b in reversed(D):
                a = (a*q+b) % p
            return a
        assert [q for q in range(p) if value(q) == 0] == grid
    grid.append(1)
    M = G(modulus)
    assert M.degree() == 8 and M.is_monic() and M.is_irreducible()
    C = fq_default_poly_ctx(modulus=M)
    Y, Z, I = C([0,1]), C([]), C([1])
    zero, one = I[0]-I[0], I[0]
    inv = lambda n: pow(n % p, -1, p)

    def J(P):
        return C([0] + [a*inv(i+1) for i, a in enumerate(P)])
    def prod(P, initial):
        r = initial
        for a in P:
            r *= a
        return r
    def qroots(Q):
        # The nonzero coefficient of degree 2 is checked at *every* lower root.
        assert Q.degree() == 2 and Q[2] != zero
        out = Q.roots()
        assert sum(m for _, m in out) == 2 and all(Q(t) == zero for t, _ in out)
        assert len(out) == 1 or out[0][0] != out[1][0]
        assert Q == Q[2]*prod(((Y-t)**m for t, m in out), I)
        return out
    def determinant(A):
        A = [r[:] for r in A]
        d = one
        for i, row in enumerate(A):
            j = next((j for j in range(i, len(A)) if A[j][i] != zero), None)
            if j is None:
                return zero
            if i != j:
                A[i], A[j] = A[j], A[i]
                d = -d
            q = A[i][i]
            d *= q
            for j in range(i+1, len(A)):
                if A[j][i] != zero:
                    r = A[j][i]/q
                    for k in range(i+1, len(A)):
                        A[j][k] -= r*A[i][k]
        return d
    def sylv(a, ad, b, bd):
        A = [[zero for _ in range(ad+bd)] for _ in range(ad+bd)]
        for i in range(bd):
            A[i][i:i+ad+1] = [a[j] for j in range(ad, -1, -1)]
        for i in range(ad):
            A[bd+i][i:i+bd+1] = [b[j] for j in range(bd, -1, -1)]
        return determinant(A)

    counts = [Counter(), Counter()]
    cases = 0
    for u, v, m, n in permutations(grid, 4):
        cases += 1
        assert (u+v) % p != 0 and (u*u+v*v-4*u*v) % p != 0
        t1 = qroots(C([v*u*u, u*u-4*u*v, u+v]))
        t3 = (-u*v*(u+v)*inv(u*u+v*v-4*u*v)) % p
        nodes = (u,v,m,n)
        K = prod((Y-x for x in nodes), I)
        denoms = [prod((x-y for y in nodes if y != x), 1) for x in nodes]
        card = [prod((Y-y for y in nodes if y != x), I)*inv(d)
                for x, d in zip(nodes, denoms)]
        if direct:
            for x, f in zip(nodes, card):
                assert all(f(y) == (one if x == y else zero) for y in nodes)
        sixth = []
        if do_end:
            for f in grid:
                if f not in nodes:
                    E6 = J(Y*(Y-f)*K)
                    sixth.append((f, [g(f) for g in card], [E6(x) for x in nodes], E6(f)))
            assert len(sixth) == 3
        for mode, ts in enumerate((t1, ((one*t3,1),))):
            co = counts[mode]
            for t, mt in ts:
                co["t"] += mt
                a,b,z = (t,u,v) if mode == 0 else (u,v,t)
                p3 = Y*(Y-a)*(Y-b)
                p4, p5, p6 = p3*(Y-z), p3*(Y-z)*(Y-m), p3*(Y-z)*(Y-m)*(Y-n)
                phi, U = J(p3), J(Y*p3)
                pu,pv,pm = [phi(x) for x in (u,v,m)]
                assert pu != zero and pv != zero
                slope = (U(v)/pv-U(u)/pu)*inv(v-u)
                L = U(u)/pu+(m-u)*slope
                W = C([J(phi)(m),J(p4)(m)])-C([pm,p4(m)])*C([m-L,L-z])
                for k, mk in qroots(W):
                    co["k"] += mt*mk
                    W4 = phi+k*p4
                    JW4, J5 = J(W4), J(p5)
                    # These four polynomials are in the fifth amplitude, not in y.
                    rp = [C([W4(x),p5(x)]) for x in nodes]
                    jp = [C([JW4(x),J5(x)]) for x in nodes]
                    T = sum((jp[i]*prod((rp[j] for j in range(4) if i != j), I)*inv(denoms[i])
                             for i in range(4)), Z)
                    if direct:
                        # Independent scaled determinant of columns (r,yr,y²r,JW5).
                        Q = [[rp[i], x*rp[i], x*x*rp[i], jp[i]] for i,x in enumerate(nodes)]
                        delta = prod((nodes[j]-nodes[i] for i in range(4) for j in range(i+1,4)),1)
                        alt = Z
                        for perm in permutations(range(4)):
                            sign = (-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))
                            alt += sign*prod((Q[i][perm[i]] for i in range(4)),I)
                        assert alt == delta*T
                    for lam, ml in qroots(T):
                        mult = mt*mk*ml
                        co["lam"] += mult
                        r = [R(lam) for R in rp]
                        assert all(x != zero for x in r), (p,u,v,m,n,mode,t,k,lam)
                        W5 = W4+lam*p5
                        JW5, J6 = J(W5), J(p6)
                        if do_gap:
                            JJW5 = J(JW5)
                            B = sum((card[i]*(J6(x)/r[i]) for i,x in enumerate(nodes)),Z)
                            H = sum((card[i]*(JJW5(x)/r[i]) for i,x in enumerate(nodes)),Z)
                            # At most cubic each; nonzero padded determinant iff
                            # finite gcd is constant and not both degrees drop.
                            assert max(B.degree(),H.degree()) == 3 and B.gcd(H).degree() == 0
                            if direct:
                                assert sylv(B,3,H,3) != zero
                            co["gap"] += mult
                        for f, F, je, jf in sixth:
                            coeff = [F[i]/r[i] for i in range(4)]
                            Ue = sum((x*d for x,d in zip(je,coeff)),zero)
                            r0,r1 = W5(f),p6(f)
                            V0,V1 = jf-r0*Ue,-r1*Ue
                            h0 = sum((JW5(x)*d for x,d in zip(nodes,coeff)),zero)
                            h1 = sum((J6(x)*d for x,d in zip(nodes,coeff)),zero)
                            W0,W1,W2 = JW5(f)-r0*h0,J6(f)-r0*h1-r1*h0,-r1*h1
                            res = W2*V0**2-W1*V0*V1+W0*V1**2
                            assert res != zero, (p,u,v,m,n,f,mode,t,k,lam)
                            if direct:
                                assert sylv(C([W0,W1,W2]),2,C([V0,V1]),1) == res
                            co["end"] += mult
    assert cases == 840
    for depth, co in enumerate(counts):
        base = 840*(2-depth)
        assert [co[k] for k in ("t","k","lam","gap","end")] == [
            base, 2*base, 4*base, 4*base*int(do_gap), 12*base*int(do_end)]
    print(p, "840 fixed prefixes; t/k/lambda/gap/end", *[
        [co[k] for k in ("t","k","lam","gap","end")] for co in counts], flush=True)
