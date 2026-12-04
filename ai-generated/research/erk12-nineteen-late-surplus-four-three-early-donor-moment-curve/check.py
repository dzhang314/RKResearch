"""Universal secant certificates for the four original grade-five inputs."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path

prior = Path(__file__).resolve().parent.parent/"erk12-nineteen-late-surplus-four-three-other-failure-honest"/"check.py"
with redirect_stdout(StringIO()):
    lib = run_path(str(prior))
for name in ("trim", "add", "scale", "sub", "mul", "val", "inv", "divrem", "solve", "det", "fixed"):
    globals()[name] = lib[name]
arithmetic = trim.__globals__


def nth(a, i):
    return a[i] if i < len(a) else 0


def integral(a):
    return trim([0]+[v*inv(i+1) for i, v in enumerate(a)])


def additive(terms):
    r = []
    for a in terms:
        r = add(r, a)
    return r


def power(a, n):
    r = [1]
    for _ in range(n):
        r = mul(r, a)
    return r


def homogeneous(f, a, b, degree):
    assert len(f) <= degree+1
    return additive(scale(mul(power(a, i), power(b, degree-i)), c) for i, c in enumerate(f))


def determinant_polynomial(cols):
    out = []
    for perm in permutations(range(4)):
        t = [(-1)**sum(a>b for i, a in enumerate(perm) for b in perm[i+1:])]
        for k, j in enumerate(perm):
            t = mul(t, cols[k][j])
        out = add(out, t)
    return out


def resultant(f, m, g, n):
    assert len(f) <= m+1 and len(g) <= n+1
    a = []
    for z, deg, reps in ((f, m, n), (g, n, m)):
        row = (z+[0]*(deg+1-len(z)))[::-1]
        for j in range(reps):
            a.append([0]*j+row+[0]*(reps-1-j))
    return det(a)


X = [0, 1]
for ell in (653, 709):
    arithmetic["ell"] = ell
    roots = [i for i in range(ell) if val(fixed, i) == 0]
    assert len(roots) == 5
    norms = [1]*4
    for beta, eps in permutations(roots, 2):
        s = beta*inv(2) % ell
        E = eps*inv(s) % ell
        rho = [-1]
        for r in roots:
            if r not in (beta, eps):
                rho = mul(rho, [-r, 1])
        P = [c*s**i*inv(val(rho, s)) % ell for i, c in enumerate(rho)]
        J = sub(P, [0, 0, 2, -1])
        assert len(J) == 4
        p2 = val(P, 2)
        q = (p2+val([j*P[j] for j in range(1, 4)], 2)+4)*inv(4*p2) % ell
        cols = []
        for k in range(3):
            rem = divrem([0]*k+P, J)[1]
            cols.append([nth(rem, i) for i in range(3)])
        mat = [list(a) for a in zip(*cols)]
        assert det(mat)

        def modm(n):
            rem = divrem(n, J)[1]
            return trim(solve(mat, [-nth(rem, i) for i in range(3)]))

        def quotient(n, m):
            out, r = divrem(add(n, mul(P, m)), J)
            assert not r
            return out

        def ypoly(n):
            f = integral(n)
            m = modm(f)
            d = add(m, scale(J, (-q*val(f, 2)-val(m, 2))*inv(val(J, 2))))
            return quotient(f, d)

        monos = [[0, 1, 1]]+[[0]*k+[1] for k in range(2, 6)]
        a = [(val(modm(n), 2)+q*val(n, 2)) % ell for n in monos]
        assert a[0]
        ns = [sub(scale(n, a[0]), scale(monos[0], b)) for n, b in zip(monos[1:], a[1:])]
        ys = [ypoly(n) for n in ns]
        zz = [quotient(n, modm(n)) for n in ns]
        assert all(len(y) <= 4 for y in ys) and all(len(z) <= 3 for z in zz)
        coeff = [[nth(y, j) for j in range(4)] for y in ys]
        dety = det(coeff)
        assert dety
        right = [[int(i == j) for j in range(4)] for i in range(4)]
        inverse = [list(a) for a in zip(*(solve(coeff, r) for r in right))]
        Z = [additive(scale(z, k) for z, k in zip(zz, row)) for row in inverse]
        I = [sum(k*val(integral(n), E) for k, n in zip(row, ns)) % ell for row in inverse]
        D = [sub(Z[j+1], mul(X, Z[j])) for j in range(3)]
        U = [[I[j+1], -I[j]] for j in range(3)]
        K = [sub(mul(D[i], U[j]), mul(D[j], U[i])) for i, j in combinations(range(3), 2)]
        ten = resultant(K[0], 4, add(K[1], K[2]), 4)
        assert ten
        sec = sub(mul(D[0], D[2]), mul(D[1], D[1]))
        v0 = [power(X, j) for j in range(4)]
        aa, bb = D[1], D[0]
        v1 = [mul(power(aa, j), power(bb, 3-j)) for j in range(4)]
        z1 = [homogeneous(z, aa, bb, 2) for z in Z]
        trace = determinant_polynomial([v0, v1, z1, [[v] for v in I]])
        eleven = resultant(sec, 6, trace, 18)
        assert eleven
        for u, z in enumerate((a[0], dety, ten, eleven)):
            norms[u] = norms[u]*z % ell
    print("prime", ell, "20 ordered pairs; norms of input pivot, cubic rank, honest 10, honest 11:", *norms)
print("four primitive columns are the entire cubic moment curve; common model eighth impossible")
print("honest 10 span and honest 11 secant/determinant both impossible, arbitrary donor read")
print("unique original off-double nonmodel donor is physical 3,4,5,6 or 7")
