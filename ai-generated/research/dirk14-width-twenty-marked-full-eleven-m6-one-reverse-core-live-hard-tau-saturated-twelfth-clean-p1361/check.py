#!/usr/bin/env python3
"""One held exact p=1361 check for the fixed paired five-sample n6 condition."""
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


def sum_polys(polys):
    s = [0]
    for q in polys:
        s = add(s, q)
    return s


def integrate(poly, inverses):
    out = trim([0] + [c * inverses[i + 1] % P for i, c in enumerate(poly)])
    assert not out[0]
    assert trim(i * out[i] for i in range(1, len(out))) == poly
    return out


def lagrange(nodes, i):
    y = nodes[i]
    others = [t for j, t in enumerate(nodes) if j != i]
    monic = product(([-t, 1] for t in others))
    den = peval(monic, y)
    assert den != 0
    answer = scale(pow(den, -1, P), monic)
    assert len(answer) == len(nodes)
    assert [peval(answer, t) for t in nodes] == [int(i == j) for j in range(len(nodes))]
    return answer


def joint_certificate(polys):
    g = [0]
    cofactors = []
    for f in polys:
        g, (u, v), _ = bezout(g, f)
        cofactors = [mul(u, z) for z in cofactors] + [v]
    assert sum_polys(mul(u, f) for u, f in zip(cofactors, polys)) == g
    if g == [0]:
        assert all(f == [0] for f in polys)
        quotients = None
    else:
        quotients = []
        for f in polys:
            q, rem = remquo(f, g)
            assert rem == [0] and mul(q, g) == f
            quotients.append(q)
    return g, cofactors, quotients


def role(r, d, deriv, inverses):
    nodes = [y for y in ROOTS if y != r]
    assert len(nodes) == 5 and r * peval(deriv, r) % P
    dr, rem = remquo(d, [-r, 1])
    assert rem == [0] and len(dr) == 6 and mul([-r, 1], dr) == d
    cardinal_primitive = integrate([0] + dr, inverses)
    jvals = []
    mvals = []
    for y in nodes:
        den = y * (y - r) % P
        val = peval(cardinal_primitive, y)
        direct = sum(
            d[k] * pow(r, j, P) * pow(y, k+1-j, P) * inverses[k+1-j]
            for k in range(1, 7) for j in range(k)
        ) % P
        assert val == direct and val != 0 and den != 0
        m = -val * pow(den, -1, P) % P
        assert m * den % P == -val % P
        jvals.append(val)
        mvals.append(m)

    b0 = [0, -r % P, 1]
    basis = [lagrange(nodes, i) for i in range(5)]
    field_primitives = [integrate(mul(b0, L), inverses) for L in basis]
    assert sum_polys(field_primitives) == integrate(b0, inverses)
    h = [product(([y, 1] for j, y in enumerate(nodes) if j != i)) for i in range(5)]
    assert all(len(hi) == 5 and hi[-1] == 1 for hi in h)
    f = sum_polys(scale(m * peval(J, r), H)
                  for m, J, H in zip(mvals, field_primitives, h))
    zs = []
    for y, j_value in zip(nodes, jvals):
        read = sum_polys(scale(m * peval(J, y), H)
                         for m, J, H in zip(mvals, field_primitives, h))
        zs.append(scale(pow(j_value, -1, P), mul([y, 1], read)))
    u, v = nodes[:2]
    gs = [
        sub(sub(scale(v-u, zs[j]), scale(v-nodes[j], zs[0])),
            scale(nodes[j]-u, zs[1]))
        for j in range(2, 5)
    ]
    polys = [f] + gs
    bounds = [4, 5, 5, 5]
    assert all(len(poly) <= degree + 1 for poly, degree in zip(polys, bounds))
    padded = [q + [0] * (degree + 1 - len(q)) for q, degree in zip(polys, bounds)]

    def evaluate_actual_formula(a, b):
        forms = [(a + b*y) % P for y in nodes]
        total = [0]
        for i, (m, L) in enumerate(zip(mvals, basis)):
            factor = m
            for j, wj in enumerate(forms):
                if i != j:
                    factor = factor * wj % P
            total = add(total, scale(factor, L))
        primitive = integrate(mul(b0, total), inverses)
        ff = peval(primitive, r)
        yy = [
            w * peval(primitive, y) * pow(jv, -1, P) % P
            for w, y, jv in zip(forms, nodes, jvals)
        ]
        gg = [
            det_numeric([[1, nodes[k], yy[k]] for k in (0, 1, i)])
            for i in (2, 3, 4)
        ]
        return [ff] + gg

    for a in range(6):
        assert evaluate_actual_formula(a, 1) == [peval(poly, a) for poly in polys]
    infinity = [poly[-1] for poly in padded]
    assert evaluate_actual_formula(1, 0) == infinity
    gcd, cofactors, quotients = joint_certificate(polys)
    finite_open = gcd != [1]
    infinite_open = all(value == 0 for value in infinity)
    return {
        "r": r, "samples_y_scaled_JKr_m": list(zip(nodes, jvals, mvals)),
        "polys_ascending_padded": padded,
        "affine_monic_joint_gcd": gcd,
        "bezout_ascending": cofactors, "gcd_quotients_ascending": quotients,
        "infinity": infinity, "affine_open": finite_open,
        "infinity_open": infinite_open,
        "empty_projective_residue": not finite_open and not infinite_open,
    }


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
    deriv = trim(i * d[i] for i in range(1, len(d)))
    rows = [role(r, d, deriv, inv) for r in ROOTS]
    checked = [entry["r"] for entry in rows if entry["empty_projective_residue"]]
    print(json.dumps({
        "prime": P, "D_roots": ROOTS, "roles": rows,
        "empty_projective_residue_roles": checked,
        "all_exact_n6_roles_excluded_by_compatible_place": bool(checked),
    }, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
