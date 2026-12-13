#!/usr/bin/env python3
"""One held exact p=1361 check for the fixed five-sample n5 condition."""
import itertools
import json
from math import isqrt

P = 1361
ROOTS = (228, 425, 610, 752, 937, 1134)


def trim(u):
    out = [x % P for x in u]
    while len(out) > 1 and not out[-1]:
        out.pop()
    return out or [0]


def add(a, b):
    return trim(
        (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
        for i in range(max(len(a), len(b)))
    )


def scale(c, a):
    return trim(c * x for x in a)


def sub(a, b):
    return add(a, scale(-1, b))


def mul(a, b):
    h = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            h[i + j] += ai * bj
    return trim(h)


def product(polys):
    out = [1]
    for a in polys:
        out = mul(out, a)
    return out


def remquo(a, b):
    assert b != [0]
    a = trim(a)
    q = [0] * max(1, len(a) - len(b) + 1)
    inv = pow(b[-1], -1, P)
    while a != [0] and len(a) >= len(b):
        j = len(a) - len(b)
        c = a[-1] * inv % P
        q[j] = c
        for i, x in enumerate(b):
            a[i + j] = (a[i + j] - c * x) % P
        a = trim(a)
    return trim(q), a


def peval(a, x):
    out = 0
    for c in reversed(a):
        out = (x * out + c) % P
    return out


def bezout(f, g):
    a, b = f, g
    ua, ub = [1], [0]
    va, vb = [0], [1]
    while b != [0]:
        q, c = remquo(a, b)
        a, b = b, c
        ua, ub = ub, sub(ua, mul(q, ub))
        va, vb = vb, sub(va, mul(q, vb))
    if a != [0]:
        c = pow(a[-1], -1, P)
        a, ua, va = scale(c, a), scale(c, ua), scale(c, va)
    assert add(mul(ua, f), mul(va, g)) == a
    if a == [0]:
        assert f == g == [0]
        divisors = None
    else:
        qf, rf = remquo(f, a)
        qg, rg = remquo(g, a)
        assert rf == rg == [0]
        assert mul(qf, a) == f and mul(qg, a) == g
        divisors = [qf, qg]
    return a, [ua, va], divisors


def det_numeric(M):
    M = [row[:] for row in M]
    n = len(M)
    d = 1
    for j in range(n):
        p = next((i for i in range(j, n) if M[i][j] % P), None)
        if p is None:
            return 0
        if p != j:
            M[p], M[j] = M[j], M[p]
            d = -d
        pivot = M[j][j] % P
        d = d * pivot % P
        ip = pow(pivot, -1, P)
        for i in range(j + 1, n):
            c = (M[i][j] * ip) % P
            for k in range(j, n):
                M[i][k] = (M[i][k] - c * M[j][k]) % P
    return d % P


def det_poly(sample):
    out = [0]
    for i, (_, m, _, _) in enumerate(sample):
        rest = [row for j, row in enumerate(sample) if i != j]
        vand = 1
        for a, b in itertools.combinations(rest, 2):
            vand = (vand * (b[0] - a[0])) % P
        lin = product(([v, u] for _, _, u, v in rest))
        sign = -1 if (i + 3) % 2 else 1
        out = add(out, scale(sign * m * vand, lin))
    assert len(out) <= 4
    padded = out + [0] * (4 - len(out))

    def observed(a, b):
        rows = []
        for y, m, u, v in sample:
            s = (a * u + b * v) % P
            rows.append([s, y * s % P, y * y * s % P, m])
        return det_numeric(rows)

    for a in (0, 1, 2, 3):
        assert observed(a, 1) == peval(out, a)
    assert observed(1, 0) == padded[3]
    return out, padded


def main():
    assert P == 1361 and all(P % i for i in range(2, isqrt(P) + 1))
    inv = {j: pow(j, -1, P) for j in range(1, 8)}
    assert all(j * ij % P == 1 for j, ij in inv.items())
    assert tuple(sorted(set(ROOTS))) == ROOTS and len(ROOTS) == 6
    assert all(1 < x < P for x in ROOTS)
    z = [P - 1, 2]
    d = add(sub(add(scale(429, product([z] * 6)),
                    scale(135, product([z] * 2))),
                scale(495, product([z] * 4))), [-5])
    assert len(d) == 7 and d[-1] != 0
    assert d == scale(d[-1], product(([-x, 1] for x in ROOTS)))
    assert peval(d, 0) == peval(d, 1) == 64
    dprime = trim(i * d[i] for i in range(1, len(d)))
    rows = []
    for r in ROOTS:
        assert 0 != r * peval(dprime, r) % P
        q, rem = remquo(d, [-r, 1])
        assert rem == [0] and len(q) == 6
        assert mul([-r, 1], q) == d
        primitive = [0, 0] + [q[k] * inv[k+2] % P for k in range(6)]
        samples = []
        for y in ROOTS:
            if y == r:
                continue
            den = y * (y - r) % P
            assert den != 0
            value = peval(primitive, y)
            direct = sum(
                d[k] * pow(r, j, P) * pow(y, k+1-j, P) * inv[k+1-j]
                for k in range(1, 7) for j in range(k)
            ) % P
            assert direct == value
            m = -value * pow(den, -1, P) % P
            assert m * den % P == -value % P
            t = (2 * y * pow(r, -1, P) - 1) % P
            u = (t*t - inv[5]) % P
            v = (t*t*t - 3*t*inv[7]) % P
            samples.append([y, m, u, v])
        assert len(samples) == 5
        f, fp = det_poly(samples[:4])
        g, gp = det_poly(samples[:3] + samples[4:])
        h, cofactors, quotients = bezout(f, g)
        infinity = [fp[3], gp[3]]
        finite_open = h != [1]
        infinite_open = infinity == [0, 0]
        rows.append({
            "r": r, "samples_y_m_J2_J3": samples,
            "cubics_ascending_padded": [fp, gp],
            "affine_monic_gcd": h, "bezout_ascending": cofactors,
            "gcd_quotients_ascending": quotients, "infinity": infinity,
            "affine_open": finite_open, "infinity_open": infinite_open,
            "empty_projective_residue": not finite_open and not infinite_open,
        })
    checked = [row["r"] for row in rows if row["empty_projective_residue"]]
    print(json.dumps({
        "prime": P, "D_roots": ROOTS, "roles": rows,
        "empty_projective_residue_roles": checked,
        "all_exact_n5_roles_excluded_by_compatible_place": bool(checked),
    }, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
