#!/usr/bin/env python3
"""One ground-only Stage A: exact first-three support at seven, no role tests."""

import json
from hashlib import sha256
from math import comb
from os import environ, pathsep
from pathlib import Path, PurePosixPath
from sys import argv

import flint
from flint import nmod_poly

P, SIZE, CAP, TRANSITIONS = 7, 7, 32, 448
PREFIX = "dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-"
PINS = (
    (PREFIX + "finite-prefix-fourth-read", "558ccb375460746ad293799b94861be3ae8aede6518d772c9de0411f60b3da7f"),
    (PREFIX + "later-fourth-late-origin-p7-good-place", "e219477eaa9d394b977c8d8aebb893e1bd8dc9721a1a9efa30ab78a76179e518"),
)
ZERO = nmod_poly([], P)
ONE = nmod_poly([1], P)
u = nmod_poly([0, 1], P)
D = 6*u - ONE
GUARDS = (
    ("u_nonzero", u),
    ("D_nonzero", D),
    ("alpha_denominator", 9*u - 2),
    ("first_three_discriminant", 4*u - ONE),
    ("excluded_u_5_over_24", 24*u - 5),
)


def need(condition, label, detail=None):
    if not condition:
        raise ValueError((label, detail))


def sha(data):
    return sha256(data).hexdigest()


def js(obj):
    return json.dumps(obj, ensure_ascii=True, sort_keys=True, separators=(",", ":"))


def emit(label, obj):
    print(label + " " + js(obj), flush=True)


def coeff(poly):
    return [int(poly[i]) for i in range(poly.degree() + 1)]


def poly_digest(poly):
    return sha(js(coeff(poly)).encode("ascii"))


def verify_inputs():
    here = Path(__file__).resolve().parent
    exact_pins = "packet\tmanifest_sha256\n" + "".join(a+"\t"+b+"\n" for a,b in PINS)
    need((here/"PINNED.tsv").read_bytes() == exact_pins.encode("ascii"), "exact pin bytes")
    env_roots = environ.get("RK_M5_INPUT_ROOTS", str(here.parent)).split(pathsep)
    need(all(env_roots) and 1 <= len(env_roots) <= 4, "input root cap")
    roots = tuple(Path(p).resolve() for p in env_roots)
    out = []
    for packet, digest in PINS:
        found = None
        for root in roots:
            manifest = root/packet/"SHA256SUMS"
            if manifest.is_file():
                data = manifest.read_bytes()
                if sha(data) == digest:
                    found = (manifest.parent, data)
                    break
        need(found is not None, "missing exact parent manifest", packet)
        folder, data = found
        rows = data.decode("ascii").splitlines()
        need(1 <= len(rows) <= 12, "parent manifest size", packet)
        seen = set()
        for row in rows:
            want, rel = row.split(maxsplit=1)
            rel = rel.removeprefix("*")
            path = PurePosixPath(rel)
            need(len(want) == 64 and path.parts and not path.is_absolute()
                 and ".." not in path.parts and rel not in seen, "parent manifest row", rel)
            need(sha((folder/rel).read_bytes()) == want, "parent payload bytes", (packet,rel))
            seen.add(rel)
        out.append({"packet": packet, "manifest": digest, "payloads": len(rows)})
    emit("pins", out)


def exact(a, b, label):
    need(bool(b), "exact division by zero", label)
    q, r = divmod(a, b)
    need(not r and q*b == a, "exact polynomial division", label)
    return q


def arrays_by_formula():
    # Ascending powers of k, then ascending index of numerical remainder.
    r0 = [u**2*D+u**3, -4*u**2*D, ZERO, ZERO, D**2]
    r1 = [-u*D**2-u*D-u**2, 4*u*D**2+4*u*D, ZERO, -4*D**2, ZERO]
    r2 = [D**2*(1-u)+u*D+u**2, -4*D**2-4*u*D, 6*D**2, ZERO, ZERO]
    c0 = u**2*(1-3*u)
    c1 = 9*u**2*(4*u-1)
    c2 = (4*u-1)*(27*u**2-12*u+1)
    return [r0, r1, r2], [c0, c1, c2]


def arrays_by_monic_reduction():
    # Use y = D*z. Its cubic is y^3 + sum(h[j]*y^j),
    # where every h[j] is integral in the polynomial base F7[u].
    h = [-u**2*D**2, u*D**2+u*D, -D-u]
    profile = [[ZERO]*5 for _ in range(5)]
    primitive = [[ZERO]*5 for _ in range(5)]
    for j in range(5):
        profile[j][4-j] = comb(4,j)*(-D)**(4-j)     # (y-D*k)^4
    primitive[4][0] = 3*ONE
    primitive[3][0] = -4*D
    primitive[2][0] = 6*u*D**2                      # 12 D^4 Q(y/D)

    def reduced(rows):
        table = [row.copy() for row in rows]
        for i in (4,3):
            high = table[i]
            for j in range(3):
                loc = i-3+j
                table[loc] = [a-h[j]*b for a,b in zip(table[loc], high, strict=True)]
            table[i] = [ZERO]*5
        return [[exact(a,D**(2-i),("monic scaling",i,j))
                 for j,a in enumerate(table[i])] for i in range(3)]

    ra = reduced(profile)
    ca = reduced(primitive)
    need(all(not x for row in ca for x in row[1:]), "primitive remainder independent of k")
    return ra, [row[0] for row in ca]


def sylvester(f, g):
    # Four shifts of the descending F row, then three shifts of G.
    need(len(f) == 4 and len(g) == 5 and f[-1] and g[-1], "exact symbolic degrees in k")
    return [[ZERO]*i + list(reversed(f)) + [ZERO]*(3-i) for i in range(4)] + [
            [ZERO]*i + list(reversed(g)) + [ZERO]*(2-i) for i in range(3)]


def det_subsets(matrix):
    det = [ZERO]*(1<<SIZE)
    det[0] = ONE
    count = 0
    for mask in range((1<<SIZE)-1):
        row = mask.bit_count()
        for j in range(SIZE):
            if (mask>>j)&1:
                continue
            count += 1
            tgt = mask | (1<<j)
            term = det[mask]*matrix[row][j]
            if (mask>>(j+1)).bit_count() & 1:
                det[tgt] = det[tgt]-term
            else:
                det[tgt] = det[tgt]+term
    need(count == TRANSITIONS, "exact determinant transition count", count)
    return det[-1]


def det_bareiss(matrix):
    a = [row.copy() for row in matrix]
    sign, prev = 1, ONE
    for j in range(SIZE-1):
        piv = next((i for i in range(j,SIZE) if a[i][j]), None)
        if piv is None:
            return ZERO
        if piv != j:
            a[piv],a[j] = a[j],a[piv]
            sign = -sign
        pivot = a[j][j]
        for i in range(j+1,SIZE):
            for k in range(j+1,SIZE):
                a[i][k] = exact(pivot*a[i][k]-a[i][j]*a[j][k],
                                prev,("Bareiss",i,j,k))
            a[i][j] = ZERO
        prev = pivot
    return sign*a[-1][-1]


def modpoly(a):
    return nmod_poly(a,P)


def u_special(f,value):
    return modpoly([int(p(value)) for p in f])


def small_ground_checks(f, g, det):
    a,b = u_special(f,3),u_special(g,3)
    need(a == modpoly([1,0,6,5]) and b == modpoly([2,1,0,6,2]),
         "u=3 literal full-degree witness")
    need(b%a == modpoly([1,2,1]) and int(a(6)) == 2 and a.gcd(b) == ONE,
         "u=3 coprimality witness")
    res = int(a.resultant(b))
    need(res != 0 and int(det(3)) == res, "u=3 exact oriented resultant", res)
    a,b = u_special(f,5),u_special(g,5)
    need(a == modpoly([5,4,6]) and b == modpoly([2,1,0,0,3]),
         "u=5 literal degree-drop witness")
    need(a == 6*modpoly([-5,1])*modpoly([-6,1]) and [int(b(i)) for i in (5,6)] == [6,4],
         "u=5 exact coprimality witness")
    need(a.gcd(b) == ONE and int(det(5)) != 0, "u=5 padded determinant witness")
    emit("ground sanity", {"admissible_prime_field_u": [3,5],
                           "det_at_3": res, "det_at_5": int(det(5)),
                           "all_admissible_prime_field_u_rejected": True})


def prime_divisors(n):
    return [j for j in range(2,n+1)
            if n%j == 0 and all(j%d for d in range(2,j))]


def check_irreducible(f):
    deg = f.degree()
    need(1 <= deg <= CAP and int(f.leading_coefficient()) == 1,
         "monic factor of bounded positive degree", coeff(f))
    check_at = {deg//d for d in prime_divisors(deg)}
    x = u%f
    z = x
    for j in range(1,deg+1):
        z = pow(z,P,f)
        if j in check_at:
            need(f.gcd(z-x) == ONE, "Frobenius proper-degree gcd", (coeff(f),j))
    need(z == x, "Frobenius terminal identity", coeff(f))
    return sorted(check_at)


def ground_factors(det):
    deg = det.degree()
    if deg:
        unit, pairs = det.factor()
    else:
        unit,pairs = int(det[0]),[]
    unit = int(unit)
    need(1 <= unit < P and unit == int(det.leading_coefficient()),
         "exact factorization scalar", unit)
    need(len(pairs) <= CAP, "factor count cap")
    pairs = sorted(pairs, key=lambda row: (row[0].degree(),coeff(row[0])))
    total = modpoly([unit])
    accounted = 0
    retained = []
    excluded = []
    rrecs = []
    for j,(f,multiplicity) in enumerate(pairs):
        m = int(multiplicity)
        need(1 <= m <= CAP, "positive bounded multiplicity", m)
        checkpoints = check_irreducible(f)
        need(all(f.gcd(other) == ONE for other,_ in pairs[:j]),
             "distinct ground factors", coeff(f))
        hits = []
        for label, guard in GUARDS:
            d = f.gcd(guard)
            need(d == ONE or d == f, "irreducible guard split", (label,coeff(f)))
            if d == f:
                hits.append(label)
        accounted += f.degree()*m
        need(accounted <= CAP, "ground multiplicity mass cap", accounted)
        total = total*f**m
        record = {"coefficients_ascending": coeff(f), "coeff_sha256": poly_digest(f),
                  "degree": f.degree(), "multiplicity": m, "proved_unit_guard_hits": hits,
                  "frobenius_proper_checks": checkpoints}
        if hits:
            excluded.append((f.degree(),m))
        else:
            need(f.degree() >= 2, "unaccounted admissible degree-one factor", coeff(f))
            retained.append((f.degree(),m))
        rrecs.append(record)
    need(accounted == deg and total == det, "full ground product including each multiplicity")
    for rec in rrecs:
        emit("factor", rec)
    emit("ground ledger", {"factorization_scalar": unit, "full_degree": deg,
                           "all_factor_degrees_and_multiplicities": [
                               (rec["degree"],rec["multiplicity"]) for rec in rrecs],
                           "retained_degree_multiplicity": retained,
                           "proved_guard_zero_degree_multiplicity": excluded,
                           "retained_mass": sum(d*m for d,m in retained),
                           "verified_product": True, "all_irreducibilities_checked": True})


def main():
    need(len(argv) == 1, "no command line arguments")
    need(flint.__version__ == "0.9.0", "exact python-flint version", flint.__version__)
    verify_inputs()
    ra,ca = arrays_by_formula()
    rd,cd = arrays_by_monic_reduction()
    need(ra == rd and ca == cd, "literal and true monic remainder arrays agree")
    r0,r1,r2 = ra
    f = [9*u**2*a-(27*u**2-12*u+1)*b for a,b in zip(r2,r1,strict=True)]
    g = [9*(4*u-1)*a-(1-3*u)*b for a,b in zip(r0,r1,strict=True)]
    need(not f[4], "F tail coefficient")
    f = f[:4]
    need(all(p.degree() <= 5 for p in f) and all(p.degree() <= 4 for p in g),
         "bidegree bound")
    matrix = sylvester(f,g)
    det = det_subsets(matrix)
    need(det == det_bareiss(matrix), "dual exact polynomial determinant")
    need(det and 0 <= det.degree() <= CAP, "nonzero bounded ground determinant")
    small_ground_checks(f,g,det)
    emit("determinant", {"coefficients_ascending": coeff(det), "coeff_sha256": poly_digest(det),
                         "degree": det.degree(), "leading": int(det.leading_coefficient()),
                         "operand_arrays_sha256": sha(js([[coeff(a) for a in f],
                                                           [coeff(a) for a in g]]).encode("ascii")),
                         "subset_transitions": TRANSITIONS, "dual_determinants_agree": True,
                         "dual_remainder_arrays_agree": True})
    ground_factors(det)
    emit("scope", {"ground_only_stage_A": True, "prime": P, "degree_cap": CAP,
                   "any_secondary_field_built": False, "any_role_test_run": False,
                   "any_later_clock_test_run": False, "stage_B_run": False,
                   "no_unrestricted_stage_bound_change": True})


if __name__ == "__main__":
    main()
