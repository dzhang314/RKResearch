#!/usr/bin/env python3
"""One fixed p643 Macaulay selector with direct successful witness checks."""
import hashlib
import json
from itertools import combinations
from math import comb, isqrt
from flint import nmod_mat

P = 643
CAP = 16
NOMINAL = (6, 7, 5, 5)
TARGETS = (1, 2, 4)
ROOTS_EXPECTED = (69, 101, 265, 322, 379, 543, 575)
MONOS = tuple((i, d - i) for d in range(CAP + 1) for i in range(d + 1))
INDEX = {m: j for j, m in enumerate(MONOS)}


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def poly(items):
    return {key: v % P for key, v in items.items() if v % P}


def const(a):
    return poly({(0, 0): a})


def scale(k, a):
    return poly({m: k * v for m, v in a.items()})


def add(*arrays):
    result = {}
    for a in arrays:
        for m, v in a.items():
            result[m] = result.get(m, 0) + v
    return poly(result)


def sub(a, b):
    return add(a, scale(-1, b))


def mul(*arrays):
    result = const(1)
    for a in arrays:
        product = {}
        for (i, j), lhs in result.items():
            for (k, l), rhs in a.items():
                m = (i + k, j + l)
                product[m] = product.get(m, 0) + lhs * rhs
        result = poly(product)
    return result


def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"))


def sha(data):
    return hashlib.sha256(canonical(data).encode("ascii")).hexdigest()


def clean_factor_coeffs(ro):
    answer = [1]
    for root in ro:
        next_row = [0] * (len(answer) + 1)
        for m, c in enumerate(answer):
            next_row[m] = (next_row[m] - root * c) % P
            next_row[m + 1] = (next_row[m + 1] + c) % P
        answer = next_row
    return answer


def horner(c, x):
    r = 0
    for value in reversed(c):
        r = (r * x + value) % P
    return r


def roots_of_l7():
    require(all(P % d for d in range(2, isqrt(P) + 1)), "prime ingress")
    raw = [(-1) ** (7 - k) * comb(7, k) * comb(7 + k, k) for k in range(8)]
    require(raw[-1] == 3432 and raw[-1] % P and 240 % P, "unit ingress")
    monic = [a * pow(raw[-1], -1, P) % P for a in raw]
    roots = tuple(z for z in range(P) if horner(monic, z) == 0)
    require(roots == ROOTS_EXPECTED and clean_factor_coeffs(roots) == monic,
            "split-root ingress")
    return roots


def make_generators(rho, clean_a, clean_b, roots):
    role = (rho, clean_a, clean_b)
    complement = [z for z in roots if z not in role]
    require(len(complement) == 4, "complement degree")
    co = clean_factor_coeffs(complement)
    s1, s2, s3, s4 = -co[3] % P, co[2], -co[1] % P, co[0]
    require(all((rho, s1, s3, s4)), f"unearned unit at role {role}")
    u, h = {(1, 0): 1}, {(0, 1): 1}
    uu, hh = mul(u, u), mul(h, h)
    uuu, hhh, hhhh = mul(uu, u), mul(hh, h), mul(hh, hh)
    d = add(scale(6, u), const(-1))
    dd = mul(d, d)
    uu1 = add(const(1), scale(-2, u),
              scale(-s1, mul(h, sub(const(1), u))),
              scale(s2, hh), scale(-s3, hhh))
    uu0 = add(mul(u, add(const(-1), u, scale(s1, h), scale(-s2, hh))),
              scale(s4, hhhh))
    j = add(mul(dd, add(const(1), scale(-1, u), scale(-s1, h), scale(s2, hh))),
            mul(u, d, add(const(1), scale(-s1, h))), uu)
    k = add(mul(dd, add(const(-1), scale(3, u))), scale(-1, mul(u, d)), scale(3, uu))
    k1 = add(scale(4, u), const(-1))
    k0 = mul(u, sub(const(1), scale(3, u)))

    # Independent reconstruction of D^2 times both original remainders.
    top = add(d, u)
    middle = mul(u, add(d, const(1)))
    cubed = (uu, scale(-1, middle), top)  # D*x^3, basis 1,x,x^2.
    extra = ({}, mul(uu, d), scale(-1, mul(middle, d)))
    fourth = tuple(add(mul(top, cubed[i]), extra[i]) for i in range(3))
    rscaled = [sub(fourth[i], scale(s1, mul(h, d, cubed[i]))) for i in range(3)]
    rscaled[0] = add(rscaled[0], scale(s4, mul(dd, hhhh)))
    rscaled[1] = sub(rscaled[1], scale(s3, mul(dd, hhh)))
    rscaled[2] = add(rscaled[2], scale(s2, mul(dd, hh)))
    cscaled = [sub(scale(3, fourth[i]), scale(4, mul(d, cubed[i]))) for i in range(3)]
    cscaled[2] = add(cscaled[2], scale(6, mul(u, dd)))
    require((rscaled[2], add(rscaled[1], rscaled[2]),
             sub(rscaled[0], mul(u, rscaled[2])), cscaled[2],
             add(cscaled[1], cscaled[2]), sub(cscaled[0], mul(u, cscaled[2]))) ==
            (j, mul(dd, uu1), mul(dd, uu0), k, mul(dd, k1), mul(dd, k0)),
            f"formal remainder disagreement at role {role}")

    y = scale(rho, h)
    y2 = mul(y, y)
    y3, y4 = mul(y2, y), mul(y2, y2)
    fourth_read = add(mul(sub(const(1), scale(3, u)), y4),
                      scale(-16, mul(u, sub(const(1), scale(3, u)), y3)),
                      scale(2, mul(u, sub(const(5), scale(6, u)), y2)),
                      scale(-20, mul(uu, y)), scale(20, uuu))
    ff = add(y2, scale(-1, y), u)
    ff0 = add(scale(15, y2), scale(-20, y), scale(30, u))
    gg0 = add(scale(12, y2), scale(-15, y), scale(20, u))
    check = sub(scale(60, mul(sub(mul(d, y), u), ff, sub(ff0, gg0))),
                mul(sub(mul(d, y, gg0), mul(u, ff0)), ff0))
    require(check == scale(15, fourth_read), f"fourth polynomial disagreement at role {role}")

    generators = (sub(mul(uu1, k), mul(j, k1)),
                  sub(mul(uu0, k), mul(j, k0)),
                  sub(mul(uu0, k1), mul(uu1, k0)),
                  fourth_read)
    require(all(max((i+j for i, j in f), default=0) <= deg
                for f, deg in zip(generators, NOMINAL)),
            f"generator degree violation at role {role}")
    return generators


def witness(generators):
    left_columns = len(MONOS)
    all_rows = []
    for f, bound in zip(generators, NOMINAL):
        for i, j in MONOS:
            if i + j <= CAP - bound:
                all_rows.append({INDEX[(i + m, j + n)]: c for (m, n), c in f.items()})
    n = len(all_rows)
    require(n == 277 and left_columns == 153, "Macaulay dimension")
    dense = []
    for i, row in enumerate(all_rows):
        vector = [0] * (left_columns + n)
        for j, c in row.items():
            vector[j] = c
        vector[left_columns + i] = 1
        dense.append(vector)
    rr, rank_augmented = nmod_mat(dense, P).rref()
    require(rank_augmented == n, "augmented identity rank")
    del dense
    degree_by_col = {INDEX[(j, j)]: j for j in TARGETS}
    candidates = {}
    rank_left = 0
    previous_pivot = -1
    reached_zero = False
    for i in range(n):
        entries = []
        for j in range(left_columns):
            v = int(rr[i, j])
            if v:
                entries.append((j, v))
        if not entries:
            reached_zero = True
            continue
        pivot, unit = entries[0]
        require(not reached_zero and unit == 1 and pivot > previous_pivot,
                "left reduced echelon form")
        previous_pivot = pivot
        rank_left += 1
        if len(entries) == 1 and pivot in degree_by_col:
            candidates[degree_by_col[pivot]] = i

    if not candidates:
        return rank_left, None
    power = min(candidates)
    target_column = INDEX[(power, power)]
    coefficients = [int(rr[candidates[power], left_columns + i]) for i in range(n)]
    check = [0] * left_columns
    for scalar, row in zip(coefficients, all_rows):
        if scalar:
            for j, c in row.items():
                check[j] = (check[j] + scalar * c) % P
    expected = [0] * left_columns
    expected[target_column] = 1
    require(check == expected, "independent original-row span witness disagreement")
    return rank_left, {"power": power, "weight": sum(c != 0 for c in coefficients),
                       "witness_sha256": sha(coefficients)}


def main():
    roots = roots_of_l7()
    ledger = []
    retained = []
    seen = set()
    for rho in roots:
        for a, t in combinations((z for z in roots if z != rho), 2):
            role = (rho, a, t)
            require(role not in seen, "repeated role")
            seen.add(role)
            try:
                generators = make_generators(rho, a, t, roots)
                rank_left, certificate = witness(generators)
            except ArithmeticError as exc:
                raise ArithmeticError(f"role {role}: {exc}") from exc
            payload = [sorted((i, j, c) for (i, j), c in f.items()) for f in generators]
            entry = {"role": role, "rank": rank_left, "generator_sha256": sha(payload),
                     "certificate": certificate}
            ledger.append(entry)
            if certificate is None:
                retained.append(entry)
    require(len(ledger) == len(seen) == 105, "role coverage")
    print(canonical({"prime": P, "degree_cap": CAP, "roles": len(ledger),
                     "certified": len(ledger) - len(retained), "retained": retained,
                     "formal_agreements": len(ledger),
                     "ledger_sha256": sha(ledger),
                     "rows": 277, "columns": 153}))


if __name__ == "__main__":
    main()
