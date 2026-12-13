#!/usr/bin/env python3
"""Held fixed p1361 affine-four selector for the exact raw-13 hard M6 scope."""

from itertools import combinations
import json
from math import isqrt

P = 1361
ROOTS = (228, 425, 610, 752, 937, 1134)


def trim(poly):
    p = [x % P for x in poly]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p or [0]


def add(a, b):
    return trim((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                for i in range(max(len(a), len(b))))


def scale(c, a):
    return trim(c * x for x in a)


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x * y
    return trim(c)


def product(polys):
    out = [1]
    for x in polys:
        out = mul(out, x)
    return out


def ev(p, y):
    v = 0
    for a in reversed(p):
        v = (v * y + a) % P
    return v


def derivative(p):
    return trim(k * p[k] for k in range(1, len(p)))


def integrate(p, inv):
    ans = trim([0] + [c * inv[j+1] % P for j, c in enumerate(p)])
    assert ans[0] == 0 and derivative(ans) == p
    return ans


def synthetic(p, root):
    source = p[:]
    p = p[:]
    answer = [0] * (len(p) - 1)
    for k in range(len(p)-1, 0, -1):
        answer[k-1] = p[k]
        p[k-1] = (p[k-1] + root*p[k]) % P
    assert p[0] == 0
    assert mul(answer, [-root, 1]) == source
    return trim(answer)


def det3(row0, row1, row2):
    a, b, c = row0
    d, e, f = row1
    g, h, i = row2
    return (a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)) % P


def role(r, inv, D):
    q = synthetic(D, r)
    assert len(q) == 6 and r * ev(derivative(D), r) % P
    gpoly = integrate([0] + q, inv)
    hpoly = integrate(gpoly, inv)
    assert len(gpoly) == 8 and len(hpoly) == 9
    rows = []
    for y in ROOTS:
        if y == r:
            continue
        g = ev(gpoly, y)
        h = ev(hpoly, y)
        direct_g = 0
        direct_h = 0
        for k in range(1, 7):
            for j in range(k):
                m = k + 1 - j
                a = D[k] * pow(r, j, P) * inv[m]
                direct_g += a * pow(y, m, P)
                direct_h += a * pow(y, m+1, P) * inv[m+1]
        assert direct_g % P == g and direct_h % P == h
        assert g != 0
        value = h * pow(g, -1, P) % P
        assert g * value % P == h
        rows.append([y, g, h, value])

    assert len(rows) == 5
    omissions = []
    for omitted, _, _, _ in rows:
        subset = [row for row in rows if row[0] != omitted]
        assert len(subset) == 4
        a, ga, _, va = subset[0]
        b, gb, _, vb = subset[1]
        assert a != b
        slope = (vb-va) * pow((b-a) % P, -1, P) % P
        intercept = (va-slope*a) % P
        assert (intercept+slope*a) % P == va and (intercept+slope*b) % P == vb
        residuals = [(value-intercept-slope*y) % P for y, _, _, value in subset[2:]]
        minors = []
        for three in combinations(subset, 3):
            m = det3(*[[g, y*g % P, h] for y, g, h, _ in three])
            minors.append(m)
        for j, (y, g, _, _) in enumerate(subset[2:]):
            assert minors[j] == ga*gb*g*(b-a)*residuals[j] % P
        compatible = not any(residuals)
        assert compatible == (not any(minors))
        omissions.append({
            "tau": omitted, "affine_intercept_slope": [intercept, slope],
            "two_residuals": residuals, "four_cleared_minors": minors,
            "compatible": compatible,
        })
    survives = [row["tau"] for row in omissions if row["compatible"]]
    return {
        "r": r, "samples_y_scaled_JK_scaled_J2K_ratio": rows,
        "omissions": omissions, "surviving_omissions": survives,
        "collecting_place": not survives,
    }


def main():
    assert P == 1361 and all(P % d for d in range(2, isqrt(P)+1))
    assert tuple(sorted(set(ROOTS))) == ROOTS and len(ROOTS) == 6
    assert all(1 < x < P for x in ROOTS)
    inv = {j: pow(j, -1, P) for j in range(1, 9)}
    assert all(j * x % P == 1 for j, x in inv.items())
    z = [P-1, 2]
    D = add(add(scale(429, product([z]*6)), scale(-495, product([z]*4))),
            add(scale(135, product([z]*2)), [-5]))
    assert len(D) == 7 and D[-1] != 0
    assert peval_guards(D)
    assert D == scale(D[-1], product(([-x, 1] for x in ROOTS)))
    roles = [role(r, inv, D) for r in ROOTS]
    collects = [row["r"] for row in roles if row["collecting_place"]]
    print(json.dumps({
        "prime": P, "D_roots": ROOTS, "roles": roles,
        "collecting_places": collects,
        "all_exact_n7_roles_excluded_by_compatible_place": bool(collects),
    }, sort_keys=True, separators=(",", ":")))


def peval_guards(d):
    return ev(d, 0) == ev(d, 1) == 64 and all(ev(d, y) == 0 for y in ROOTS)


if __name__ == "__main__":
    main()
