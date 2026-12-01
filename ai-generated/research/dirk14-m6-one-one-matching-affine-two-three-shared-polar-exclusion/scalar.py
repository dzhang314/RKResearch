#!/usr/bin/env python3
"""Fixed subset eliminants for the genuine degree-three through degree-five pole moments."""
from functools import reduce
from hashlib import sha256
from itertools import combinations
from math import factorial, isqrt
from sys import argv
from flint import nmod_mat, nmod_poly

assert len(argv) == 2 and argv[1] in ("fast", "direct")
direct = argv[1] == "direct"
Dfixed = (1, -27, 225, -825, 1485, -1287, 429)
for p in (202751, 202987):
    assert p > 41 and 429 % p and all(p % i for i in range(2, isqrt(p) + 1))
    P = lambda a=(): nmod_poly(list(a), p)
    X, O, Z = P([0, 1]), P([1]), P()
    inv = lambda a: pow(int(a) % p, -1, p)
    prod = lambda ps: reduce(lambda a, b: a*b, ps, O)
    def det(A, B, m, n):
        assert A.degree() <= m and B.degree() <= n
        rows = [[int(A[i-j]) if 0 <= i-j <= m else 0 for j in range(n)] +
                [int(B[i-j]) if 0 <= i-j <= n else 0 for j in range(m)]
                for i in range(m+n)]
        return ((-1)**(m*n)*int(nmod_mat(rows, p).det())) % p
    def interp(ev, degree):
        if direct:
            ts = range(11, 12 + degree)
            V = nmod_mat([[pow(t, j, p) for j in range(degree+1)] for t in ts], p)
            vals = nmod_mat([[ev(t)] for t in ts], p)
            coeff = V.inv()*vals
            ans = P(int(coeff[j, 0]) for j in range(degree+1))
        else:
            ts = range(degree+1)
            values = [ev(t) for t in ts]
            ans, card = Z, O
            for t in ts:
                ans += card * values[0]
                card = card * (X-t) * inv(t+1)
                values = [(b-a) % p for a, b in zip(values, values[1:])]
        assert all(int(ans(t)) == ev(t) for t in range(ts[-1]+1, ts[-1]+5))
        return ans

    D = P(Dfixed) * inv(429)
    if direct:
        us = tuple(t for t in range(p) if int(D(t)) == 0)
    else:
        us = tuple(sorted(int(a) for a, k in D.roots() if k == 1))
    assert len(us) == 6 and 0 not in us and 1 not in us and {(1-t) % p for t in us} == set(us)
    assert prod(X-u for u in us) == D
    print(p, "complete simple proper residues", us)
    for d in (3, 4, 5):
        guard = prod((X-s)**(s-2) for s in range(3, d+2))
        gd = d*(d-1)//2
        assert guard.degree() == gd and int(guard[gd]) == 1
        reg, marks = 0, 0
        H = sha256()
        for ss in combinations(us, d):
            miss = tuple(u for u in us if u not in ss)
            if direct:
                C = prod(X-u for u in ss)
            else:
                C, r = divmod(D, prod(X-u for u in miss))
                assert r.is_zero()
            assert C.degree() == d and int(C[d]) == 1 and all(int(a) != 0 for a in C)
            assert all(int(C(u)) == 0 for u in ss) and all(int(C(u)) != 0 for u in miss)
            cs = tuple(map(int, C))
            C0 = [prod(j-X for j in range(i+2, d+2)) * (cs[i]*factorial(i+1)) for i in range(d+1)]
            C1 = [prod(j-X for j in range(i+3, d+3)) * (cs[i]*factorial(i+2)*inv(2)) for i in range(d+1)]
            assert all(c.degree() == d-i for L in (C0, C1) for i, c in enumerate(L))
            if direct:
                # Verify both coefficient arrays independently from moments normalized at 0 and 1.
                for t in range(12, 20):
                    z0 = 1
                    z1 = 1
                    for j in range(2,d+2): z0 = z0*(j-t) % p
                    for j in range(3,d+3): z1 = z1*(j-t) % p
                    for v in miss + (0,1,2,3):
                        m, n, b0, b1 = 1, 1, cs[0], cs[0]
                        for j in range(1, d+1):
                            m = m*v*(j+1)*inv(j+1-t) % p
                            n = n*v*(j+2)*inv(j+2-t) % p
                            b0 = (b0+cs[j]*m) % p
                            b1 = (b1+cs[j]*n) % p
                        assert b0*z0 % p == sum(int(c(t))*pow(v,i,p) for i,c in enumerate(C0)) % p
                        assert b1*z1 % p == sum(int(c(t))*pow(v,i,p) for i,c in enumerate(C1)) % p
            for u in miss:
                A = sum((c*pow(u,j,p) for j,c in enumerate(C0)),Z)
                B = sum((c*pow(u,j,p) for j,c in enumerate(C1)),Z)
                assert A.degree() == B.degree() == d, (p,d,ss,u,A,B)
                assert (det(A,B,d,d) != 0 if direct else A.gcd(B).degree()==0), (p,d,ss,u,A.gcd(B))
                marks += 1
                H.update((repr(("marked",ss,u,tuple(map(int,A)),tuple(map(int,B))))+"\n").encode())
            def F0(t): return P(int(a(t)) for a in C0)
            def F1(t): return P(int(a(t)) for a in C1)
            def resA(t):
                L,R=F0(t),F1(t)
                assert L.degree()==R.degree()==d
                return det(L,R,d,d) if direct else int(L.resultant(R))
            def resB(t):
                L=F0(t);R=L.derivative()
                assert L.degree()==d and R.degree()==d-1
                return det(L,R,d,d-1) if direct else int(L.resultant(R))
            a,b=d*d,d*(d-1)
            RA,RB=interp(resA,a),interp(resB,b)
            assert RA.degree()==a and RB.degree()==b, (p,d,ss,RA.degree(),RB.degree())
            A,r=divmod(RA,guard);B,s=divmod(RB,guard)
            assert r.is_zero() and s.is_zero() and A.degree()==a-gd and B.degree()==b-gd
            assert (det(A,B,a-gd,b-gd) != 0 if direct else A.gcd(B).degree()==0), (p,d,ss,A.gcd(B))
            reg += 1
            H.update((repr(("regular",ss,tuple(map(int,A)),tuple(map(int,B))))+"\n").encode())
        assert (reg,marks)=={3:(20,60),4:(15,30),5:(6,6)}[d]
        print("degree",d,"marked/regular",marks,reg,"outer degrees",a,b,
              "exact guard degree",gd,"residual degrees",a-gd,b-gd,"sha256",H.hexdigest())
