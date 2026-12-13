"""Held exact p131 selector. No sweep, extension, or guard removal."""
import hashlib
import json
from math import comb
from pathlib import Path
import re
import sys

P = 131
ELL = 3432
DEG = 60
FIT = 61
HELD = 4
TOTAL = 65
H = [14, -336, 2520, -8400, 13860, -11088, 3432]
L7 = [(-1) ** (7 - k) * comb(7, k) * comb(7 + k, k)
      for k in range(8)]
EXPECTED_LEADS = (42, 61)
HEX = re.compile(r"[0-9a-f]{64}\Z")


def need(flag, message):
    if not flag:
        raise SystemExit("selector: " + message)


def file_sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def below(root, relative):
    relative = Path(relative)
    need(not relative.is_absolute() and ".." not in relative.parts,
         f"unsafe file reference {relative}")
    resolved = (root / relative).resolve()
    need(resolved.is_relative_to(root) and resolved.is_file(),
         f"absent file reference {relative}")
    return resolved


def check_inputs(repo, here):
    lines = (here / "PINNED.tsv").read_text(encoding="ascii").splitlines()
    need(len(lines) == 2, "exact two-parent ingress")
    pins = {}
    for line in lines:
        fields = line.split("\t")
        need(len(fields) == 2, "malformed parent pin")
        expected, relative = fields
        need(HEX.fullmatch(expected) is not None and relative not in pins,
             "malformed or duplicate parent digest")
        manifest = below(repo, relative)
        need(manifest.name == "SHA256SUMS" and file_sha(manifest) == expected,
             f"parent manifest mismatch {relative}")
        seen = set()
        for entry in manifest.read_text(encoding="ascii").splitlines():
            need("  " in entry, f"malformed parent payload line {relative}")
            digest, name = entry.split("  ", 1)
            need(HEX.fullmatch(digest) is not None and name not in seen,
                 f"malformed or duplicate parent payload {relative}")
            need(file_sha(below(manifest.parent, name)) == digest,
                 f"parent payload mismatch {relative}:{name}")
            seen.add(name)
        need(seen == {"README.md", "PINNED.tsv"}, f"parent payload set {relative}")
        pins[relative] = expected
    return pins


def clean(coeffs):
    f = [v % P for v in coeffs]
    while f and f[-1] == 0:
        f.pop()
    return f


def const(c):
    return clean([c])


def inv(nonzero):
    need(nonzero % P != 0, "zero inverse")
    return pow(nonzero % P, P - 2, P)


def add(f, g):
    z = [0] * max(len(f), len(g))
    for i, v in enumerate(f):
        z[i] += v
    for i, v in enumerate(g):
        z[i] += v
    return clean(z)


def scale(f, c):
    return clean(c * v for v in f)


def sub(f, g):
    return add(f, scale(g, -1))


def prod(f, g):
    if not f or not g:
        return []
    z = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            z[i + j] += x * y
    return clean(z)


def evaluate(f, x):
    answer = 0
    for v in reversed(f):
        answer = (answer * x + v) % P
    return answer


def quotient_and_remainder(f, g):
    need(bool(g), "zero polynomial divisor")
    rem = list(f)
    quot = [0] * max(0, len(f) - len(g) + 1)
    i_lead = inv(g[-1])
    while len(rem) >= len(g):
        off = len(rem) - len(g)
        coef = rem[-1] * i_lead % P
        quot[off] = coef
        for j, v in enumerate(g):
            rem[off + j] = (rem[off + j] - coef * v) % P
        while rem and rem[-1] == 0:
            rem.pop()
    return clean(quot), rem


def make_q(z, hz):
    need(hz == evaluate(H, z) and hz != 0, "sample guard")
    num = sub(scale(clean(H), evaluate(L7, z)), scale(clean(L7), hz))
    factor = clean([-z, 1])
    v, rem = quotient_and_remainder(num, factor)
    need(not rem and prod(v, factor) == num
         and len(v) == 7 and v[-1] == (-ELL * hz) % P, "sextic quotient")
    q = scale(v, inv(v[-1]))
    need(len(q) == 7 and q[-1] == 1, "monic sextic")
    return q


def determinant(rows):
    n = len(rows)
    need(n <= 11 and all(len(row) == n for row in rows), "matrix size cap")
    a = [row.copy() for row in rows]
    answer = 1
    for j in range(n):
        k = next((i for i in range(j, n) if a[i][j]), None)
        if k is None:
            return 0
        if k != j:
            a[k], a[j] = a[j], a[k]
            answer = -answer
        v = a[j][j]
        answer = answer * v % P
        inverse = inv(v)
        for i in range(j + 1, n):
            factor = a[i][j] * inverse % P
            if factor:
                for h in range(j + 1, n):
                    a[i][h] = (a[i][h] - factor * a[j][h]) % P
            a[i][j] = 0
    return answer % P


def multiplication_norm(q, f):
    need(len(q) == 7 and q[-1] == 1 and len(f) <= 6, "role degree cap")
    columns = []
    for j in range(6):
        _, col = quotient_and_remainder(clean([0] * j + f), q)
        columns.append(col + [0] * (6 - len(col)))
    return determinant([[columns[j][i] for j in range(6)]
                        for i in range(6)])


def sylvester_norm(q, f):
    need(len(q) == 7 and q[-1] == 1 and len(f) <= 6, "role degree cap")
    if not f:
        return 0
    m, n = 6, len(f) - 1
    rows = []
    for j in range(n):
        rows.append([0] * j + q[::-1] + [0] * (n - 1 - j))
    for j in range(m):
        rows.append([0] * j + f[::-1] + [0] * (m - 1 - j))
    return determinant(rows)


def primary_roles(z, q):
    # Monic synthetic division with the omitted clock as formal variable U.
    quintic = [[] for _ in range(6)]
    quintic[5] = [1]
    for k in range(4, -1, -1):
        quintic[k] = add(const(q[k + 1]), clean([0] + quintic[k + 1]))
    f, g = [], []
    diff = clean([-1, 1])
    diff_power = [[1]]
    for _ in range(5):
        diff_power.append(prod(diff_power[-1], diff))
    for k, ck in enumerate(quintic):
        f = add(f, scale(ck, pow(z, k, P) * inv(k + 2)))
        average = []
        for j in range(k + 1):
            average = add(average, scale(diff_power[j], comb(k, j) * inv(j + 1)))
        g = add(g, prod(ck, average))
    return f, g


def independent_roles(z, q):
    # Direct divided difference of q(X)-q(U), then reflected harmonic G.
    f = [0] * 6
    for i in range(1, 7):
        for k in range(i):
            f[i - 1 - k] += q[i] * pow(z, k, P) * inv(k + 2)

    reflected = [(-1) ** j * sum(q[i] * comb(i, j)
                                  for i in range(j, 7)) % P
                 for j in range(7)]
    harmonic = 0
    g = [0] * 6
    for j in range(1, 7):
        harmonic = (harmonic + inv(j)) % P
        coef = -reflected[j] * harmonic
        for k in range(j):
            g[k] += coef * (-1) ** k * comb(j - 1, k)
    return clean(f), clean(g)


def sample(z, hz):
    q = make_q(z, hz)
    roles_a = primary_roles(z, q)
    roles_b = independent_roles(z, q)
    need(roles_a == roles_b, f"independent role polynomial mismatch at {z}")
    primary = tuple(multiplication_norm(q, f) for f in roles_a)
    direct = tuple(sylvester_norm(q, f) for f in roles_b)
    need(primary == direct, f"independent norm mismatch at {z}")
    return (pow(hz, 5, P) * primary[0] % P,
            pow(hz, 10, P) * primary[1] % P)


def newton(values):
    poly, basis = [], [1]
    for x, y in values:
        step = (y - evaluate(poly, x)) * inv(evaluate(basis, x)) % P
        poly = add(poly, scale(basis, step))
        basis = prod(basis, clean([-x, 1]))
    return poly


def lagrange(values):
    omega = [1]
    for x, _ in values:
        omega = prod(omega, clean([-x, 1]))
    poly = []
    for x, y in values:
        numerator, rem = quotient_and_remainder(omega, clean([-x, 1]))
        need(not rem, "Lagrange quotient")
        poly = add(poly, scale(numerator, y * inv(evaluate(numerator, x))))
    return poly


def bezout(f, g):
    r0, r1 = f, g
    u0, u1, v0, v1 = [1], [], [], [1]
    while r1:
        q, r = quotient_and_remainder(r0, r1)
        r0, r1 = r1, r
        u0, u1 = u1, sub(u0, prod(q, u1))
        v0, v1 = v1, sub(v0, prod(q, v1))
    need(bool(r0), "unexpected zero gcd")
    c = inv(r0[-1])
    return scale(r0, c), scale(u0, c), scale(v0, c)


def main():
    need(len(sys.argv) == 3, "expected root and bundle paths")
    repo = Path(sys.argv[1]).resolve(strict=True)
    here = Path(sys.argv[2]).resolve(strict=True)
    pins = check_inputs(repo, here)
    need(ELL % P != 0 and FIT == DEG + 1 and TOTAL == FIT + HELD,
         "constant ingress")

    q_limit = scale(clean(H), inv(ELL))
    g_limit_a = primary_roles(0, q_limit)[1]
    g_limit_b = independent_roles(0, q_limit)[1]
    need(g_limit_a == g_limit_b, "wrong limiting role agreement")
    # The hand ledger gives this polynomial in Y=1-U, not in U.
    reflected_limit = clean((-1) ** j * sum(g_limit_a[i] * comb(i, j)
                                            for i in range(j, len(g_limit_a)))
                            for j in range(len(g_limit_a)))
    need(reflected_limit == [44, 109, 16, 28, 95, 122],
         "wrong reflected limiting role polynomial")
    norm_limit_a = multiplication_norm(q_limit, g_limit_a)
    norm_limit_b = sylvester_norm(q_limit, g_limit_b)
    need(norm_limit_a == norm_limit_b == 13, "wrong limiting reverse norm")
    leaders = (pow(ELL, 5, P) * inv(pow(7, 6, P)) % P,
               pow(ELL, 10, P) * norm_limit_a % P)
    need(leaders == EXPECTED_LEADS, "wrong exact leaders")

    admissible = [(z, evaluate(H, z)) for z in range(P) if evaluate(H, z)]
    need(len(admissible) >= TOTAL, "too few ground samples")
    slots = []
    for z, hz in admissible[:TOTAL]:
        f, g = sample(z, hz)
        slots.append([z, f, g])
    need(len(slots) == TOTAL and len({item[0] for item in slots}) == TOTAL,
         "slot coverage")

    polys = []
    for k in (1, 2):
        values = [(row[0], row[k]) for row in slots[:FIT]]
        n = newton(values)
        a = lagrange(values)
        need(n == a, "interpolation coefficient mismatch")
        need(len(n) == DEG + 1 and n[-1] == leaders[k - 1],
             "degree or leader mismatch")
        need(all(evaluate(n, row[0]) == row[k] for row in slots),
             "fit or held point mismatch")
        polys.append(n)

    f, g = polys
    d, u, v = bezout(f, g)
    need(d[-1] == 1 and add(prod(u, f), prod(v, g)) == d,
         "Bezout multiply-back")
    qf, rf = quotient_and_remainder(f, d)
    qg, rg = quotient_and_remainder(g, d)
    need(not rf and not rg and prod(qf, d) == f and prod(qg, d) == g,
         "gcd divisibility multiply-back")

    report = {
        "schema": "moving-weighted-origin-crossed-degree60-p131-v1",
        "prime": P, "pins": pins, "admissible": len(admissible),
        "fit_count": FIT, "held_count": HELD, "dual_sample_agreements": TOTAL,
        "limiting_reverse_norm": norm_limit_a, "leaders": leaders,
        "limiting_reverse_role_in_one_minus_omitted_clock": reflected_limit,
        "slots": slots, "held": slots[FIT:],
        "ascending_polynomials": polys, "ascending_gcd": d,
        "ascending_bezout": [u, v], "ascending_gcd_quotients": [qf, qg],
        "bezout_multiply_back": True, "gcd_divisions_multiply_back": True,
        "disposition": "coprime" if d == [1] else "retain",
    }
    print(json.dumps(report, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
