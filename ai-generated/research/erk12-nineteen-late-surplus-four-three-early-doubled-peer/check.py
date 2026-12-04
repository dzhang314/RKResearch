"""Finite-free unit certificates for the two-late-doubled-peers exclusion."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations, permutations
from math import isqrt
from pathlib import Path
from runpy import run_path

prior = Path(__file__).resolve().parent.parent/"erk12-nineteen-late-surplus-four-three-no-ninth-witness"/"check.py"
with redirect_stdout(StringIO()):
    lib = run_path(str(prior))
for name in ("A", "base", "slim", "plus", "times", "sc", "ev", "integ", "synthetic",
             "sum0", "fixed", "mul", "scale", "val", "inv", "trim"):
    globals()[name] = lib[name]
outer = A.__init__.__globals__


def ipdiv(f, g):
    g = slim(g)
    assert g
    lead = g[-1].reciprocal()
    r, q = slim(f), []
    while len(r) >= len(g):
        n = len(r)-len(g)
        c = r[-1]*lead
        q = plus(q, [0]*n+[c])
        r = plus(r, [0]*n+sc(g, -c))
    return q, r


def small_det(mat):
    n = len(mat)
    total = A(0)
    for idx in permutations(range(n)):
        v = A((-1)**sum(i>j for k, i in enumerate(idx) for j in idx[k+1:]))
        for k, i in enumerate(idx):
            v *= mat[k][i]
        total += v
    return total


def solve3(mat, rhs):
    assert len(mat) == len(rhs) == 3
    den = small_det(mat).reciprocal()
    return [den*small_det([[rhs[i] if k == j else mat[i][k] for k in range(3)]
                           for i in range(3)]) for j in range(3)]


def modneg(f, mod, matrix):
    rhs = ipdiv(f, mod)[1]
    return slim(solve3(matrix, [-rhs[i] if i < len(rhs) else A(0) for i in range(3)]))


def minor_polys(ys, u, v):
    out = []
    for i, j, k in combinations(range(4), 3):
        z = plus(sc(ys[i], u[j]*v[k]-u[k]*v[j]), sc(ys[j], u[k]*v[i]-u[i]*v[k]))
        out.append(plus(z, sc(ys[k], u[i]*v[j]-u[j]*v[i])))
    return out


def res2(minors):
    f, g = minors[0], plus(minors[1], plus(minors[2], minors[3]))
    rows = []
    for z in (f, g):
        assert len(z) <= 3
        a = (z+[A(0)]*(3-len(z)))[::-1]
        rows.extend([a+[A(0)], [A(0)]+a])
    return small_det(rows)


for ell in (653, 709):
    base["ell"], outer["ell"], outer["modulus"] = ell, ell, None
    assert all(ell % d for d in range(2, isqrt(ell)+1))
    roots = [i for i in range(ell) if val(fixed, i) == 0]
    assert len(roots) == 5
    norms = [1]*4
    dim = 0
    for beta, eps in permutations(roots, 2):
        rho = [-1]
        for root in roots:
            if root not in (beta, eps):
                rho = mul(rho, [-root, 1])
        crit = trim([v*2**i*(1+i*inv(2)) for i, v in enumerate(rho)])
        assert len(crit) == 4
        outer["modulus"] = scale(crit, inv(crit[-1]))
        dim += len(crit)-1
        s = A([0, 1])
        D, E = A(beta)/s, A(eps)/s
        w3 = ev(slim(rho), s)
        P = [A(v)*s**i/w3 for i, v in enumerate(rho)]
        J = plus(P, [0, 0, -2, 1])
        assert len(J) == 4
        p2 = ev(P, A(2))
        L = plus([A(4)/3, -1], sc(synthetic(plus([1], sc(J, -1/p2)), A(2)), A(1)/3))
        assert ev(L, A(2)) == -(4+p2)/(3*p2)
        W0 = sc(slim([0, 0, 0, -20, 15, -3]), A(1)/12)
        W1 = sc(slim([14, -3, -3]), A(1)/12)
        cols = [ipdiv([0]*i+P, J)[1] for i in range(3)]
        mat = [[col[i] if i < len(col) else A(0) for col in cols] for i in range(3)]
        def modm(z):
            return modneg(z, J, mat)
        def condition(z):
            return ev(modm(z), A(2))+ev(z, A(2))/p2
        n0 = slim([0, 1, 1])
        a0 = condition(n0)
        assert a0.norm()
        basis = []
        for i in range(2, 6):
            n = slim([0]*i+[1])
            basis.append(plus(sc(n, a0), sc(n0, -condition(n))))
        av, bv, iv, cv, ie, ys, mvs, ls = [], [], [], [], [], [], [], []
        for n in basis:
            m, z = modm(n), integ(n)
            assert condition(n) == 0
            lam = 3*ev(n, A(2))/4
            q = modm(z)
            c = plus(q, sc(J, (-ev(z, A(2))/p2-ev(q, A(2)))/p2))
            y, rem = ipdiv(plus(z, times(P, c)), times([-2, 1], J))
            assert not rem and len(y) <= 3
            ys.append(y)
            av.append(ev(n, D)+lam*ev(W0, D))
            bv.append(ev(m, D)+lam*(ev(W1, D)-ev(L, D)))
            iv.append(ev(z, D))
            cv.append(ev(c, D))
            ie.append(ev(z, E))
            mvs.append(ev(m, D))
            ls.append(lam)
        lhs = [[bv[i], -iv[i], -cv[i]] for i in range(3)]
        v, g, d = solve3(lhs, [-x for x in av[:3]])
        z8 = [a+v*b for a, b in zip(av, bv)]
        assert all(a == g*i+d*c for a, i, c in zip(z8, iv, cv))
        slope = d-g*v
        u = ev(W0, D)+(ev(W1, D)-ev(L, D))*v
        pd = ev(P, D)
        v9 = pd-v-g*v*(v-pd)/slope
        r = (v9-v)/slope
        assert u.norm() and r.norm()
        z9 = [ev(n, D)+v9*m+lam*u*(1-r*g) for n, m, lam in zip(basis, mvs, ls)]
        checks = [res2(minor_polys(ys, av, bv)), small_det(lhs),
                  small_det([[ie[i], z8[i], z9[i]] for i in range(3)]),
                  res2(minor_polys(ys, z8, z9))]
        for k, x in enumerate(checks):
            norm = x.norm()
            assert norm
            norms[k] = norms[k]*norm % ell
    assert dim == 60
    print("split prime", ell, "full parameter dimension", dim, "gate norms", *norms)
print("neither peer through seven forces two original doubled rows at eight and nine")
print("tenth honest and tenth model both excluded; at least one doubled peer occurs by seven")
