#!/usr/bin/env python3
"""Exact resultant replay for the causal first-four / grade-nine pair.

Pure Python standard library; fixed Lobatto coefficients only. No moving
clock, individual stage weight, or candidate parameter is inverted mod p.
"""
from itertools import combinations, permutations
from math import comb, factorial, isqrt, prod

D = (1, -27, 225, -825, 1485, -1287, 429)
ROOTS = {
    202751: (8122, 39185, 86172, 116580, 163567, 194630),
    202987: (9318, 19286, 22445, 180543, 183702, 193670),
}
EXPECTED = {202751: [191698, 71245, 193242, 6666, 33154, 99084],
            202987: [198794, 169703, 53595, 35202, 170518, 2011]}


class Fp:
    def __init__(self, p):
        self.p = p

    def trim(self, v):
        v = [x % self.p for x in v]
        while v and v[-1] == 0:
            v.pop()
        return v

    def co(self, v, i):
        return v[i] if i < len(v) else 0

    def c(self, v):
        return self.trim([v])

    def inv(self, v):
        return pow(v % self.p, -1, self.p)

    def at(self, v, x):
        u = 0
        for a in reversed(v):
            u = (u * x + a) % self.p
        return u

    def add(self, v, w):
        return self.trim(self.co(v, i) + self.co(w, i) for i in range(max(len(v), len(w))))

    def sc(self, v, k):
        return self.trim(k * a for a in v)

    def mul(self, v, w):
        if not v or not w:
            return []
        out = [0] * (len(v) + len(w) - 1)
        for i, a in enumerate(v):
            for j, b in enumerate(w):
                out[i + j] += a * b
        return self.trim(out)

    def sum(self, fs):
        v = []
        for w in fs:
            v = self.add(v, w)
        return v

    def product(self, fs):
        v = [1]
        for w in fs:
            v = self.mul(v, w)
        return v

    def hull(self, nodes):
        return self.product(((-r) % self.p, 1) for r in nodes)

    def cards(self, nodes):
        return {
            r: self.sc(self.hull(x for x in nodes if x != r),
                       self.inv(prod(r - x for x in nodes if x != r)))
            for r in nodes
        }

    def J(self, v, x):
        return sum(a * self.inv(i + 1) * pow(x, i + 1, self.p)
                   for i, a in enumerate(v)) % self.p

    def leg(self, n):
        return self.trim((-1)**(n-j) * comb(n, j) * comb(n+j, j) for j in range(n+1))

    def div(self, f, g):
        f, g = self.trim(f), self.trim(g)
        d = len(g) - 1
        j = self.inv(g[-1])
        q = [0] * max(0, len(f) - d)
        while len(f) > d:
            k = len(f) - 1 - d
            a = q[k] = f[-1] * j % self.p
            for i in range(d):
                f[i + k] = (f[i + k] - a * g[i]) % self.p
            f.pop()
            while f and f[-1] == 0:
                f.pop()
        return self.trim(q), f

    def rem(self, f, g):
        return self.div(f, g)[1]

    def exact(self, f, g):
        q, r = self.div(f, g)
        assert not r
        return q

    def res(self, f, g):
        """Euclidean resultant; any recurrent leading pivot is tested nonzero."""
        d, e = len(f)-1, len(g)-1
        if not f or not g:
            return 0
        if e == 0:
            return pow(g[0], d, self.p)
        r = self.rem(f, g)
        if not r:
            return 0
        h = len(r)-1
        return (-1)**(d*e) * pow(g[-1], d-h, self.p) * self.res(g, r) % self.p

    def norm(self, f, g):
        """Norm of g modulo monic f by literal multiplication determinant."""
        n = len(f)-1
        assert n > 0 and f[-1] == 1
        cols = [self.rem([0]*i + g, f) for i in range(n)]
        M = [[self.co(col, i) for col in cols] for i in range(n)]
        out = 1
        for j in range(n):
            pivot = next((i for i in range(j, n) if M[i][j]), None)
            if pivot is None:
                return 0
            if pivot != j:
                M[pivot], M[j] = M[j], M[pivot]
                out = -out
            a = M[j][j]
            out = out*a % self.p
            inv = self.inv(a)
            for i in range(j+1, n):
                b = M[i][j]*inv
                for k in range(j+1, n):
                    M[i][k] = (M[i][k] - b*M[j][k]) % self.p
        return out % self.p

    def interp(self, vals):
        diff = list(vals)
        basis, out = [1], []
        for i in range(len(vals)):
            out = self.add(out, self.sc(basis, diff[0]))
            diff = [(b-a) % self.p for a, b in zip(diff, diff[1:])]
            basis = self.sc(self.mul(basis, [(-i) % self.p, 1]), self.inv(i+1))
        return out


def setup(p):
    B = Fp(p)
    assert all(p % i for i in range(2, isqrt(p)+1))
    R = tuple(x for x in range(p) if B.at(D, x) == 0)
    assert R == ROOTS[p] and 0 not in R and 1 not in R
    assert B.sc(B.hull(R), 429) == B.trim(D)
    assert set(R) == {(1-r) % p for r in R}
    assert all((a-2*b) % p for a, b in permutations(R, 2))
    all_nodes = (*R, 0, 1)
    beta = {r: B.J(h, 1) for r, h in B.cards(all_nodes).items()}
    assert all(beta.values())
    assert all(beta[r] == B.inv(56*B.at(B.leg(7), r)**2) for r in all_nodes)
    assert all(sum(beta[r]*pow(r, i, p) for r in all_nodes) % p == B.inv(i+1)
               for i in range(14))
    return B, R, beta


def tables(B, R, beta, z, e):
    X = tuple(r for r in R if r != z)
    U = tuple(r for r in X if r != e)
    p5 = [0]+B.hull(X)
    assert all(p5[1:])
    cardinal5 = B.cards(X)
    cardinal4 = B.cards(U)
    # Inverse anchored Vandermonde: a_r=C_r(m) then rho_r=F5'(r)*a_r.
    weight = {
        r: [0]+[B.co(cardinal5[r], j-1)*B.inv(r*cardinal5[r][4]) % B.p
                for j in range(1, 6)]
        for r in X
    }
    four = {
        t: {
            r: cardinal4[r][3]*B.J(B.sc([0]+cardinal4[t], B.inv(t)), r) % B.p
            for r in U
        }
        for t in U
    }
    alpha = (1-z) % B.p
    h8 = B.add(B.leg(6), B.leg(7))
    h9 = B.add(B.leg(5), B.leg(6))
    assert B.at(h8, alpha)
    jalpha = B.add(B.sc(h9, B.at(h8, alpha)), B.sc(h8, -B.at(h9, alpha)))
    assert B.at(jalpha, 0) == B.at(jalpha, alpha) == 0
    clean = {r: beta[(1-r) % B.p]*B.at(jalpha, 1-r) % B.p for r in X}
    return X, U, p5, weight, four, clean


def moment_polys(B, p5):
    def pr(u, v):
        return B.product([1, (-k) % B.p] for k in range(u, v+1))
    m = [B.sc(pr(j+1, 5), factorial(j)) for j in range(1, 6)]
    f = [B.sc(pr(j+1, 6), p5[j]*factorial(j)*B.inv(720)) for j in range(1, 7)]
    assert f[-1] == [1]
    return m, f


def ratios(B, weight, m):
    return {r: B.sum(B.sc(v, w[j]) for j, v in enumerate(m, 1)) for r, w in weight.items()}


def gates(B, X, U, four, clean, rho, a, b, delta):
    ca, cb = a**3*(a-2*b), b**3*(2*a-b)

    def cancelled(t, V):
        tail = B.product(rho[r] for r in V if r not in (t, a, b))
        if t == a:
            return B.sc(tail, ca*(b-a))
        if t == b:
            return B.sc(tail, cb*(a-b))
        ell_t = B.add(B.sc(rho[a], ca*(b-t)), B.sc(rho[b], cb*(a-t)))
        return B.mul(ell_t, tail)

    T = B.sum(B.mul(cancelled(t, U), B.sum(B.sc(rho[r], four[t][r]) for r in U))
              for t in U)
    K = B.sum(B.sc(cancelled(r, X), clean[r]) for r in X)
    return T, B.mul(delta, K), B.add(B.sc(rho[a], ca), B.sc(rho[b], cb))


def run(p):
    B, R, beta = setup(p)
    resonances = B.product([(-B.inv(j)) % p, 1] for j in range(2, 6)
                           for _ in range(3*(j-1)))
    assert len(resonances) == 31
    resonances1 = B.product([(-B.inv(j)) % p, 1] for j in range(2, 6)
                            for _ in range(j-1))
    assert len(resonances1) == 11
    count = [0, 0, 0]
    result = [1] * 6
    pair_degrees = {}
    for z in R:
        for e in (r for r in R if r != z):
            X, U, p5, weight, four, clean = tables(B, R, beta, z, e)
            m, f = moment_polys(B, p5)

            def atS(s):
                fS = [B.at(w, s) for w in f]
                mS = [[0]*(j-1)+[B.at(w, s)] for j, w in enumerate(m, 1)]
                return fS, ratios(B, weight, mS), [s*e % p, 1]

            samples = [atS(s) for s in range(56)]
            for a, b in combinations(U, 2):
                tvals, hvals, dvals = [], [], []
                for fS, rho, delta in samples:
                    T, H, DD = gates(B, X, U, four, clean, rho, a, b, delta)
                    tvals.append(B.norm(fS, T))
                    hvals.append(B.norm(fS, H))
                    if len(dvals) < 19:
                        dvals.append(B.norm(fS, DD))
                # Exact degree bounds are proved in the manuscript. Includes
                # one independent sample beyond each interpolation degree.
                rt = B.interp(tvals[:54])
                rh = B.interp(hvals[:55])
                assert all(B.at(rt, s) == tvals[s] for s in range(54, 56))
                assert B.at(rh, 55) == hvals[55]
                rt = B.exact(rt, resonances)
                rh = B.exact(rh, resonances)
                rd = B.interp(dvals[:18])
                assert B.at(rd, 18) == dvals[18]
                rd = B.exact(rd, resonances1)
                assert len(rt) == 24 and len(rh) == 25 and len(rd) == 8
                # T is paid but not separating. Report its common slope
                # degree without using a mod-p common root as an actual fit.
                f0, g0 = rh, rt
                while g0:
                    f0, g0 = g0, B.rem(f0, g0)
                degree = len(f0)-1
                pair_degrees[degree] = pair_degrees.get(degree, 0)+1
                rz = B.res(rh, rd)
                assert rz, (p, z, e, a, b, "constant L common slope")
                for i, v in enumerate((rt[-1], rh[-1], rd[-1], rz)):
                    result[i] = result[i]*v % p
                count[0] += 1

                for j in range(2, 7):
                    s = B.inv(j)
                    if j <= 5:
                        fS, rho, delta = atS(s)
                        q = B.exact(fS, [0]*(j-1)+[1])
                        assert len(q) == 7-j and q[0] and q[-1] == 1
                        _, _, DD = gates(B, X, U, four, clean, rho, a, b, delta)
                        rz = B.norm(q, DD)
                        assert rz, (p, z, e, a, b, j, "nonzero intercept")
                        result[4] = result[4]*rz % p
                        count[1] += 1
                    # A=0: the only possibly live moments are m1 and mj
                    # through order 6. For j=6 that means only m1 on X.
                    m0 = [[] for _ in range(6)]
                    m0[0] = B.c(p5[j])
                    m0[j-1] = B.c(-p5[1])
                    rho = ratios(B, weight, m0[:5])
                    _, _, DD = gates(B, X, U, four, clean, rho, a, b, B.c(s*e))
                    assert len(DD) == 1 and DD[0], (p, z, e, a, b, j, "zero intercept")
                    result[5] = result[5]*DD[0] % p
                    count[2] += 1
    assert count == [180, 720, 900]
    assert result == EXPECTED[p]
    assert pair_degrees == {19: 180}
    print(p, "generic/fixed-A≠0/fixed-A=0", count,
          "lead T/H/D; H,D resultant; fixed constant-L norm/value products:", result)
    print(p, "T,H residual gcd counts (diagnostic, not an exclusion)", pair_degrees)


if __name__ == "__main__":
    for prime in ROOTS:
        run(prime)
