#!/usr/bin/env python3
"""One bounded F_131 replay of the exact degree-120 two-mask norms."""

import hashlib
import json
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
import sys

P = 131
ELL = 3432
H = (14, -336, 2520, -8400, 13860, -11088, 3432)
L7 = (-1, 56, -756, 4200, -11550, 16632, -12012, 3432)
DEG = 120
FIT = 121
HELD = 4
K = 6
PAIRS = tuple(combinations(range(K), 2))
N = 15


def require(test, label):
    if not test:
        raise RuntimeError(label)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pin_inputs(repo):
    rows = Path(__file__).with_name("PINNED.tsv").read_text(encoding="utf-8").splitlines()
    require(len(rows) == 4 and rows[0] == "packet\tmanifest_sha256", "pin manifest shape")
    seen = set()
    for row in rows[1:]:
        name, expected = row.split("\t")
        require(Path(name).name == name and name not in seen and len(expected) == 64,
                "pin name/hash shape")
        seen.add(name)
        folder = repo / "ai-generated" / "research" / name
        raw = (folder / "SHA256SUMS").read_bytes()
        require(sha(raw) == expected, "input manifest mismatch: " + name)
        listed = set()
        for item in raw.decode("utf-8").splitlines():
            checksum, leaf = item.split("  ", 1)
            require(Path(leaf).name == leaf and leaf not in listed and len(checksum) == 64,
                    "input payload path/hash shape: " + name)
            listed.add(leaf)
            require(sha((folder / leaf).read_bytes()) == checksum,
                    "input payload mismatch: " + name + "/" + leaf)
        require("README.md" in listed, "missing pinned written proof: " + name)
    return len(seen)


def jline(obj):
    return json.dumps(obj, separators=(",", ":"), sort_keys=True)


def digest(obj):
    return sha((jline(obj) + "\n").encode("ascii"))


def ev(coeff, a):
    ans = 0
    for c in reversed(coeff):
        ans = (ans * a + c) % P
    return ans


def legendre(n):
    return tuple((-1) ** (n-k) * comb(n, k) * comb(n+k, k) for k in range(n+1))


def inv(a):
    return pow(a % P, -1, P)


def qmonic(a, independent):
    ha, la = ev(H, a), ev(L7, a)
    require(ha != 0, "zero H at evaluated parameter")
    if independent:
        def dcoef(coeff, j):
            return sum(coeff[m] * pow(a, m-j-1, P) for m in range(j+1, len(coeff))) % P
        q = [(la * dcoef(H, j) - ha * dcoef(L7, j)) % P for j in range(K+1)]
    else:
        numerator = [(la * (H[j] if j < len(H) else 0) - ha * L7[j]) % P
                     for j in range(K+2)]
        q = [0] * (K+1)
        q[K] = numerator[K+1]
        for j in range(K-1, -1, -1):
            q[j] = (numerator[j+1] + a * q[j+1]) % P
        require(numerator[0] == (-a * q[0]) % P, "nonzero exact x-a remainder")
    require(q[-1] == -ELL * ha % P and q[-1] != 0, "sextic leader")
    # Check the full multiplication also in the independent divided-difference path.
    for j in range(K+2):
        target = (la * (H[j] if j < len(H) else 0) - ha * L7[j]) % P
        got = ((q[j-1] if j else 0) - a * (q[j] if j <= K else 0)) % P
        require(got == target, "Q(Z,X) multiply-back")
    d = inv(q[-1])
    return ha, [d * x % P for x in q]


def companion(q):
    require(len(q) == K+1 and q[-1] == 1, "monic sextic")
    return [[(-q[i] if j == K-1 else int(i == j+1)) % P for j in range(K)]
            for i in range(K)]


def primary_st(m):
    s = [[(m[i][k] * (j == l) - m[j][k] * (i == l) +
           (i == k) * m[j][l] - (j == k) * m[i][l]) % P
          for k, l in PAIRS] for i, j in PAIRS]
    t = [[(m[i][k] * m[j][l] - m[j][k] * m[i][l]) % P
          for k, l in PAIRS] for i, j in PAIRS]
    return s, t


def held_st(m):
    unit = [[int(i == j) for i in range(K)] for j in range(K)]
    columns = list(zip(*m))

    def wedge(u, v):
        return [(u[i] * v[j] - u[j] * v[i]) % P for i, j in PAIRS]

    s_cols, t_cols = [], []
    for k, l in PAIRS:
        s_cols.append([(x+y) % P for x, y in
                       zip(wedge(columns[k], unit[l]), wedge(unit[k], columns[l]))])
        t_cols.append(wedge(columns[k], columns[l]))
    return [list(row) for row in zip(*s_cols)], [list(row) for row in zip(*t_cols)]


def identity():
    return [[int(i == j) for j in range(N)] for i in range(N)]


def mm(a, b):
    cols = tuple(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) % P for col in cols] for row in a]


def plus(a, c, b):
    return [[(a[i][j] + c * b[i][j]) % P for j in range(N)] for i in range(N)]


def scale(c, a):
    return [[c * x % P for x in row] for row in a]


def primary_quartic(q, s, t):
    eye = identity()
    g = [None] * 4 + [eye, scale(0, eye)]
    for k in range(3, -1, -1):
        g[k] = plus(plus(scale(q[k+2], eye), 1, mm(s, g[k+1])), -1, mm(t, g[k+2]))
    return g[:5]


def held_quartic(q, s, t):
    eye = identity()
    hh = [eye, s]
    for k in range(2, 5):
        hh.append(plus(mm(s, hh[k-1]), -1, mm(t, hh[k-2])))
    g = []
    for k in range(5):
        result = scale(0, eye)
        for n in range(5-k):
            result = plus(result, q[k+2+n], hh[n])
        g.append(result)
    return g


def det_elimination(a):
    b = [row[:] for row in a]
    d = 1
    for j in range(N):
        i = next((i for i in range(j, N) if b[i][j]), None)
        if i is None:
            return 0
        if i != j:
            b[i], b[j] = b[j], b[i]
            d = -d
        u = b[j][j]
        d = d * u % P
        iu = inv(u)
        for i in range(j+1, N):
            r = b[i][j] * iu % P
            if r:
                for k in range(j+1, N):
                    b[i][k] = (b[i][k] - r * b[j][k]) % P
            b[i][j] = 0
    return d % P


def det_newton(a):
    powers = [0]
    b = a
    for k in range(1, N+1):
        powers.append(sum(b[i][i] for i in range(N)) % P)
        if k != N:
            b = mm(b, a)
    elem = [1]
    for k in range(1, N+1):
        elem.append(sum((-1)**(i-1) * elem[k-i] * powers[i] for i in range(1, k+1))
                    * inv(k) % P)
    return elem[N]


def evaluate(a, held):
    ha, q = qmonic(a, held)
    m = companion(q)
    s, t = held_st(m) if held else primary_st(m)
    if held:
        require(mm(s, t) == mm(t, s), "commuting wedge pair operators")
    g = held_quartic(q, s, t) if held else primary_quartic(q, s, t)
    out = []
    for j in (1, 2):
        d = scale(0, identity())
        if held:
            for k in range(4, -1, -1):
                d = plus(scale(a, d), inv(j+k+1), g[k])
            determinant = det_newton(d)
        else:
            for k in range(5):
                d = plus(d, pow(a, k, P) * inv(j+k+1) % P, g[k])
            determinant = det_elimination(d)
        out.append(pow(ha, 10, P) * determinant % P)
    return out


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def add(a, b, scale_b=1):
    c = [0] * max(len(a), len(b))
    for k, x in enumerate(a):
        c[k] = x
    for k, x in enumerate(b):
        c[k] = (c[k] + scale_b * x) % P
    return trim(c)


def prod(a, b):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = (c[i+j] + x*y) % P
    return trim(c)


def divrem(a, b):
    require(bool(b), "zero divisor in polynomial Euclidean step")
    u = inv(b[-1])
    r = a[:]
    q = [0] * max(0, len(a)-len(b)+1)
    while len(r) >= len(b):
        k = len(r)-len(b)
        q[k] = r[-1] * u % P
        for j, x in enumerate(b):
            r[k+j] = (r[k+j] - q[k] * x) % P
        trim(r)
    return trim(q), r


def gcd_bezout(a, b):
    r, s = a, b
    u0, v0, u1, v1 = [1], [], [], [1]
    while s:
        q, t = divrem(r, s)
        r, s = s, t
        u0, u1 = u1, add(u0, prod(q, u1), -1)
        v0, v1 = v1, add(v0, prod(q, v1), -1)
    require(bool(r), "both exact norm arrays are zero")
    a0 = inv(r[-1])
    g, u, v = ([a0*x % P for x in f] for f in (r, u0, v0))
    require(add(prod(u, a), prod(v, b)) == g, "gcd Bezout multiply-back")
    qa, ra = divrem(a, g)
    qb, rb = divrem(b, g)
    require(not ra and not rb and prod(g, qa) == a and prod(g, qb) == b,
            "gcd divisor multiply-back")
    return g, u, v


def interpolate(xs, ys):
    require(len(xs) == len(ys) == FIT and len(set(xs)) == FIT, "interpolation data shape")
    dd = list(ys)
    for k in range(1, FIT):
        for i in range(FIT-1, k-1, -1):
            dd[i] = (dd[i] - dd[i-1]) * inv(xs[i] - xs[i-k]) % P
    f = [dd[-1]]
    for k in range(FIT-2, -1, -1):
        f = add(prod(f, [(-xs[k]) % P, 1]), [dd[k]])
    return f


def main():
    require(len(sys.argv) == 2, "usage: selector.py REPO_ROOT")
    pins = pin_inputs(Path(sys.argv[1]).resolve(strict=True))
    require(P == 131 and all(P % d for d in range(2, isqrt(P)+1)), "prime")
    require(len(PAIRS) == N and K == 6 and N == 15 and FIT == DEG+1 == 121 and HELD == 4,
            "fixed evaluation dimensions")
    l6 = legendre(6)
    require(legendre(7) == L7 and H == tuple(
        (l6[k] if k < len(l6) else 0) + L7[k] for k in range(1, K+2)),
        "literal shifted Legendre and H provenance")
    require((l6[0]+L7[0]) == 0 and H[-1] == L7[-1] == ELL and H[0] == 14,
            "literal leading/constant coefficients")
    require(all(d % P for d in (*range(1, 8), ELL)), "coefficient denominator units")
    eligible = [a for a in range(P) if ev(H, a)]
    require(len(eligible) >= FIT+HELD and eligible[0] == 0, "bounded ground evaluation counts")
    fit, held = eligible[:FIT], eligible[FIT:FIT+HELD]
    rows = [[a, *evaluate(a, False)] for a in fit]
    norm = [interpolate(fit, [row[j] for row in rows]) for j in (1, 2)]
    leaders = [pow(ELL, 10, P) * pow(inv(j+5), 15, P) % P for j in (1, 2)]
    require(all(len(f) == DEG+1 and f[-1] == leader and f[0]
                for f, leader in zip(norm, leaders)), "full degrees/earned leaders/nonzero at zero")
    require(all([ev(f, a) for f in norm] == row[1:] for a, row in zip(fit, rows)),
            "fit polynomial multiply-back")
    held_rows = [[a, *evaluate(a, True)] for a in held]
    require(all([ev(f, a) for f in norm] == row[1:] for a, row in zip(held, held_rows)),
            "four independent held-out determinant checks")
    g, u, v = gcd_bezout(*norm)
    print(jline({"kind":"shape", "prime":P, "degree_each":DEG, "leaders":leaders,
                 "input_pins":pins, "pair_indices_each":N, "eligible":len(eligible),
                 "fit_evaluations":len(rows), "held_evaluations":len(held_rows)}))
    print(jline({"kind":"value_ledger", "fit_parameter_ids":fit, "held_values":held_rows,
                 "all_125_rows_sha256":digest(rows+held_rows)}))
    print(jline({"kind":"norm_arrays", "ascending":norm,
                 "separate_sha256":[digest(f) for f in norm], "array_sha256":digest(norm)}))
    print(jline({"kind":"gcd", "monic_ascending":g, "degree":len(g)-1,
                 "bezout_hashes":[digest(u),digest(v)], "multiply_back":True,
                 "guard_erasure":False}))


if __name__ == "__main__":
    main()
