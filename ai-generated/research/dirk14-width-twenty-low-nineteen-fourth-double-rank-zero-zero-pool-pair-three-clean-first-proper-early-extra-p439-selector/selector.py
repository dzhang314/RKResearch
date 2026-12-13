#!/usr/bin/env python3
"""Source-only bounded p439 early-extra two-norm gate. No field extensions."""

import ast
from fractions import Fraction
import hashlib
from itertools import combinations
import json
from math import comb, isqrt
from pathlib import Path
import sys

P = 439
Y = 6
ELL = 3432
H = (14, -336, 2520, -8400, 13860, -11088, 3432)
L7 = (-1, 56, -756, 4200, -11550, 16632, -12012, 3432)
E = (-9, 36, -52, 26)
K = 6
N = 15
PAIRS = tuple(combinations(range(K), 2))
DEGREES = (105, 120)
FIT = 121
HELD = 4
SOURCE = "dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-early-proper-two-mask-p131-selector"
SOURCE_SHA = "b49599bc1c180e976aa11f27ab1d500faf35187cf49703f746e774b9cbc54495"
HELPERS = (
    "ev", "legendre", "inv", "qmonic", "companion", "primary_st", "held_st",
    "identity", "mm", "plus", "scale", "primary_quartic", "held_quartic",
    "det_elimination", "det_newton", "trim", "add", "prod", "divrem",
    "gcd_bezout", "interpolate",
)


def require(test, label):
    if not test:
        raise RuntimeError(label)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def jline(obj):
    return json.dumps(obj, separators=(",", ":"), sort_keys=True)


def digest(obj):
    return sha((jline(obj) + "\n").encode("ascii"))


def check_inputs(repo):
    root = repo / "ai-generated" / "research"
    rows = Path(__file__).with_name("PINNED.tsv").read_text(encoding="utf-8").splitlines()
    require(len(rows) == 4 and rows[0] == "packet\tmanifest_sha256", "exact three pins")
    seen = set()
    for row in rows[1:]:
        name, expected = row.split("\t")
        require(Path(name).name == name and name not in seen and len(expected) == 64,
                "pin name/hash shape")
        seen.add(name)
        base = root / name
        raw = (base / "SHA256SUMS").read_bytes()
        require(sha(raw) == expected, "input manifest mismatch: " + name)
        listed = set()
        for item in raw.decode("utf-8").splitlines():
            checksum, leaf = item.split("  ", 1)
            require(Path(leaf).name == leaf and leaf not in listed and len(checksum) == 64,
                    "input payload name/hash shape: " + name)
            listed.add(leaf)
            require(sha((base / leaf).read_bytes()) == checksum,
                    "input payload mismatch: " + name + "/" + leaf)
        require("README.md" in listed, "missing source proof: " + name)
    require(SOURCE in seen, "shared wedge source not pinned")
    helper = (root / SOURCE / "selector.py").read_bytes()
    require(sha(helper) == SOURCE_SHA, "exact shared executable helper source")
    return helper


def load_helpers(raw):
    nodes = ast.parse(raw.decode("utf-8"), filename=SOURCE + "/selector.py")
    keep = [n for n in nodes.body if isinstance(n, ast.FunctionDef) and n.name in HELPERS]
    require(len(keep) == len(HELPERS) and {n.name for n in keep} == set(HELPERS),
            "exact helper AST ingress")
    require(all(not n.decorator_list for n in keep), "helper decorators")
    mod = ast.fix_missing_locations(ast.Module(body=keep, type_ignores=[]))
    env = {k: globals()[k] for k in ("P", "ELL", "H", "L7", "K", "N", "PAIRS", "FIT", "require", "comb")}
    exec(compile(mod, SOURCE + "/selector.py", "exec"), env)
    return env


def rational_coefficient_check():
    u = Fraction(3, 13)
    d, k1, k0 = 6*u-1, 4*u-1, u*(1-3*u)
    kk = (3*u-1)*(9*u-1)
    us = (1-2*u, u-1, 1, -1)
    vs = (u*(u-1), u, -u, 0, 1)
    js = (d*d*(1-u)+u*d+u*u, -d*d-u*d, d*d, 0)
    f = tuple(13**3*(kk*a-b) for a, b in zip(us, js))
    g = tuple(13**3*(k1*a-k0*b) for a, b in zip(vs, (*us, 0)))
    require(f == (-954, 1080, -1053, 728) and g == (-54, 81, -117, 156, -169),
            "cleared first-three coefficient identity")


def forms_primary(z, g, k):
    eye = g[4]
    z2, z3, z4 = z*z % P, z*z*z % P, pow(z, 4, P)
    plus, scale = k["plus"], k["scale"]
    f = scale(-954*z3, eye)
    f = plus(f, -1080*Y*z2, g[3])
    f = plus(f, -1053*Y**2*z, g[2])
    f = plus(f, -728*Y**3, g[1])
    h = scale(-54*z4, eye)
    h = plus(h, -81*Y*z3, g[3])
    h = plus(h, -117*Y**2*z2, g[2])
    h = plus(h, -156*Y**3*z, g[1])
    h = plus(h, -169*Y**4, g[0])
    return f, h


def forms_held(z, g, k):
    plus, scale, inv = k["plus"], k["scale"], k["inv"]
    eye = k["identity"]()
    require(g[4] == eye, "monic complementary quartic in held path")
    s1, s2, s3, s4 = scale(-1, g[3]), g[2], scale(-1, g[1]), g[0]
    u = 3*inv(13) % P
    d, k1, k0 = 6*u-1, 4*u-1, u*(1-3*u)
    kk = (3*u-1)*(9*u-1)
    z2, z3, z4 = z*z % P, pow(z, 3, P), pow(z, 4, P)
    u13 = scale((1-2*u)*z3, eye)
    u13 = plus(u13, -(1-u)*Y*z2, s1)
    u13 = plus(u13, Y*Y*z, s2)
    u13 = plus(u13, -Y**3, s3)
    j23 = scale((1-u)*z3, eye)
    j23 = plus(j23, -Y*z2, s1)
    j23 = plus(j23, Y**2*z, s2)
    j23 = scale(d*d, j23)
    j23 = plus(j23, u*d*z3+u*u*z3, eye)
    j23 = plus(j23, -u*d*Y*z2, s1)
    u04 = scale(u*(-1+u)*z4, eye)
    u04 = plus(u04, u*Y*z3, s1)
    u04 = plus(u04, -u*Y**2*z2, s2)
    u04 = plus(u04, Y**4, s4)
    f = scale(13**3, plus(scale(kk, u13), -1, j23))
    h = scale(13**3, plus(scale(k1, u04), -k0*z, u13))
    return f, h


def multiplicity_census(q, k):
    require(len(q) == 7 and q[-1] == 1, "sextic census ingress")
    deriv = [i*q[i] % P for i in range(1, 7)]
    gcd, divrem, prod = k["gcd_bezout"], k["divrem"], k["prod"]

    def divide(f, g):
        t, r = divrem(f, g)
        require(not r and prod(t, g) == f, "squarefree census division multiply-back")
        return t

    repeated = gcd(q, deriv)[0]
    work = divide(q, repeated)
    rebuild, ledger = [1], []
    m = 1
    while work != [1]:
        require(1 <= m <= 6, "squarefree census iteration bound")
        share = gcd(work, repeated)[0]
        exact = divide(work, share)
        if exact != [1]:
            require(len(exact) > 1 and exact[-1] == 1, "exact multiplicity factor")
            ledger.append([m, len(exact)-1])
            for unused in range(m):
                rebuild = prod(rebuild, exact)
        work, repeated = share, divide(repeated, share)
        m += 1
    require(repeated == [1] and rebuild == q and sum(m*d for m,d in ledger) == 6,
            "squarefree census full degree/multiply-back")
    return ledger


def evaluate(z, held, k):
    ha, q = k["qmonic"](z, held)
    shape = multiplicity_census(q, k)
    comp = k["companion"](q)
    if held:
        s, t = k["held_st"](comp)
        require(k["mm"](s, t) == k["mm"](t, s), "held wedge operators commute")
        g = k["held_quartic"](q, s, t)
        operands = forms_held(z, g, k)
        require(operands == forms_primary(z, g, k), "held exact numerator forms agree")
        det = k["det_newton"]
    else:
        s, t = k["primary_st"](comp)
        g = k["primary_quartic"](q, s, t)
        operands = forms_primary(z, g, k)
        det = k["det_elimination"]
    out = [pow(ha, 10, P) * det(a) % P for a in operands]
    return [z, *out, shape]


def main():
    require(len(sys.argv) == 2, "usage: selector.py REPO_ROOT")
    helpers = load_helpers(check_inputs(Path(sys.argv[1]).resolve(strict=True)))
    k = helpers
    require(P == 439 and Y == 6 and all(P % i for i in range(2, isqrt(P)+1)), "fixed prime")
    require(DEGREES == (105, 120) and len(PAIRS) == N == 15 and K == 6 and FIT == 121
            and HELD == 4, "fixed caps")
    require(tuple(sum(c*x**i for i,c in enumerate(E)) % 5 for x in range(5))
            == (1,1,3,3,2), "constant field irreducibility")
    require(sum(c*Y**i for i,c in enumerate(E)) == 9*P and E[-1] % P
            and sum(i*E[i]*Y**(i-1) for i in range(1,4)) % P == 25,
            "simple pinned y place")
    require(all(x % P for x in (ELL, 13, 26, Y, -954, -54, 448, *range(1,N+1))),
            "coefficient and determinant denominator units")
    l6 = k["legendre"](6)
    require(k["legendre"](7) == L7 and H == tuple(
        (l6[i] if i < len(l6) else 0) + L7[i] for i in range(1,8))
        and H[-1] == L7[-1] == ELL and H[0] == 14 and H[1]+14*L7[1] == 448,
        "literal shifted Legendre and zero-clock derivative")
    rational_coefficient_check()
    h_values = [k["ev"](H, z) for z in range(P)]
    admissible = [z for z, h in enumerate(h_values) if h]
    bad_h = [z for z, h in enumerate(h_values) if not h]
    require(len(bad_h) <= 6 and len(admissible) >= FIT+HELD and admissible[0] == 0,
            "formula-only interpolation hole census")
    fit, held = admissible[:FIT], admissible[FIT:FIT+HELD]
    rows = [evaluate(z, False, k) for z in fit]
    norms = [k["interpolate"](fit, [r[j] for r in rows]) for j in (1,2)]
    leaders = [pow(ELL, 10, P)*pow(c, 15, P) % P for c in (-954,-54)]
    require(all(len(a) == d+1 and a[-1] == l for a,d,l in zip(norms,DEGREES,leaders)),
            "exact full degrees and unit leaders")
    zero_g = pow(H[0],10,P)*pow(-169*Y**4,15,P)*pow(32*k["inv"](ELL),10,P) % P
    require(zero_g and norms[1][0] == zero_g, "independent nonzero G norm at zero")
    require(all([k["ev"](a,z) for a in norms] == r[1:3] for z,r in zip(fit,rows)),
            "all fitted values multiply-back")
    held_rows = [evaluate(z, True, k) for z in held]
    require(all([k["ev"](a,z) for a in norms] == r[1:3] for z,r in zip(held,held_rows)),
            "four independent held values")
    gg, uu, vv = k["gcd_bezout"](*norms)
    print(jline({"kind":"shape", "prime":P, "y":Y, "degrees":DEGREES, "leaders":leaders,
                 "checked_pins":3, "fit":FIT, "held":HELD, "role_slots":(FIT+HELD)*N,
                 "formula_H_zero_only":bad_h, "field_degree":1, "G_at_zero":zero_g}))
    ledger = rows + held_rows
    print(jline({"kind":"values", "all_rows":ledger, "rows_sha256":digest(ledger),
                 "repeated_q_ids":[r[0] for r in ledger if r[3] != [[1,6]]]}))
    print(jline({"kind":"norms", "ascending":norms, "combined_sha256":digest(norms)}))
    print(jline({"kind":"gcd", "ascending":gg, "degree":len(gg)-1,
                 "bezout_ascending":[uu,vv], "multiply_back":True, "guard_erasure":False}))


if __name__ == "__main__":
    main()
