#!/usr/bin/env python3
"""Held one-M0 obstruction for the four-column movable-raw12 pencil."""

import argparse
from hashlib import sha256
from itertools import combinations, permutations
import json
from pathlib import Path

BASE = "ai-generated/research/"
OLD = "erk12-size6-release-fixed-fold/receipt.json"
H3 = "erk12-late-three-clock-rank-determinant/receipt.json"
H4_DIR = "erk12-raw15-19-collision-and-second-host-wedge/"
H4 = H4_DIR + "receipt.json"
HELPER = H4_DIR + "check_raw15_19_wedge.py"
RANK_PROOF = "erk12-late-three-clock-rank-determinant/README.md"
PROOF = "4193d1096368f0fa62b393dab6a3abef2e8d0f1694ef1568ee47c8ba3d131ce8"
PIN = {
    OLD: "d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    H3: "b41591110f3fb590bfba4e4f182ba8bdf7fe2d13eab3869f9406c66656b08d64",
    H4: "f633a9b9b84f9c5c1474d2c92bbb1099eb04d21c2e3307400bd9bb5a6669a207",
    HELPER: "1a56a65555039cbb347e09ea3f87fd9657777632756a772cdde43a9462be6113",
    RANK_PROOF: "7a2aca9755e648dbf2d5837891441910baaba24bc62162cbfcc39f387048ceca",
}
REPS = (10, 11, 12, 13, 14, 15, 16, 18, 19)
VISITS = (12, 13, 14, 15, 16, 18, 19)
CAP = {
    "input_bytes_each": 65536,
    "receipt_bytes": 16384,
    "interval_ops": 768,
    "integer_divisions": 0,
    "register_bits": 4096,
    "external_wall_seconds": 10,
    "external_memory_mib": 128,
}


def need(ok, label):
    if not ok:
        raise ArithmeticError(label)


def authenticated(path, digest):
    with path.open("rb") as f:
        data = f.read(CAP["input_bytes_each"] + 1)
    need(0 < len(data) <= CAP["input_bytes_each"] and sha256(data).hexdigest() == digest,
         "pinned file: " + str(path))
    return data


def ingress(repo, proof):
    authenticated(proof, PROOF)
    files = {k: authenticated(repo / BASE / k, b) for k, b in PIN.items()}
    original, paid3, paid4 = map(json.loads, (files[OLD], files[H3], files[H4]))
    need(original["endpoint_format"] == "hex endpoints, scaled by 2^-768"
         and original["repeated_group"] == 16
         and tuple(w["rep"] for w in original["scalar_groups"]) == REPS,
         "literal original suffix order and one pooled old repeat")
    need(paid3["status"] == "NONZERO_COMMON_AFFINE_DETERMINANT"
         and paid4["status"] == "NONZERO_WEDGE_EXCLUDES_SOLE_NONCOLLIDING_PROJECTED_PARAMETER"
         and paid3["endpoint_scale"] == paid4["endpoint_scale"] == "2^-768"
         and paid3["proof_sha256"] == PIN[RANK_PROOF]
         and paid3["inputs"][OLD] == paid4["inputs"][OLD] == PIN[OLD]
         and paid3["inputs"][H4] == PIN[H4] and paid4["checker_sha256"] == PIN[HELPER],
         "unchanged actual h3/h4 moment arrays in the identical old chart")
    path = repo / BASE / HELPER
    p = {"__name__": "_pinned_interval_primitives_only", "__file__": str(path)}
    exec(compile(files[HELPER], str(path), "exec", dont_inherit=True), p)
    need(p["NOPS"] == 0 and p["BITS"] == 768 and tuple(p["REPS"]) == REPS,
         "authenticated interval primitives installed without running previous ingress")
    p["CAP"] = dict(p["CAP"], interval_ops=CAP["interval_ops"],
                    integer_divisions=CAP["integer_divisions"], register_bits=CAP["register_bits"])
    read = p["read"]
    c = {z["rep"]: read(z["clock"]) for z in original["scalar_groups"]}
    c[13] = c[13].meet(p["O"])
    w = {z["rep"]: read(z["weight"]) for z in original["scalar_groups"] if z["rep"] in VISITS}
    m3 = tuple(z.by(60) for z in map(read, paid3["joined_m0_to_m5"]))
    m4 = tuple(z.by(60) for z in map(read, paid4["joined_hprime_moments_m0_through_m4"]))
    unit = p["S"] // 256
    for i, byte in ((10, 106), (11, 20), (12, 222), (16, 200)):
        need(byte*unit <= c[i].lo <= c[i].hi <= (byte+1)*unit, "fixed source/old center clock guard")
    need(len(m3) == 6 and len(m4) == 5 and len(w) == 7, "fixed array and seven old visits")
    return p, c, w, m3, m4


def one_base_moment(p, c, w):
    roots = (p["Z"], p["A0"], p["RHO"], c[10], c[11])
    poly = [p["O"]]
    for x in roots:
        poly = p["pmul"](poly, [x.by(-1), p["O"]])
    need(len(poly) == 6, "H2 degree five")
    direct = p["total"](a.by(60//(i+1)) for i, a in enumerate(poly))
    old = p["total"](w[i]*p["prod"](c[i]-z for z in roots) for i in VISITS).by(60)
    return direct.meet(old), (direct, old)


def columns(c, m3, m4, M0):
    center, gamma = c[12], c[16]
    M = [M0]
    for a in m3:
        M.append(a + center*M[-1])
    base0, base1 = tuple(M[1:]), tuple(M[:-1])

    def difference(m):
        return tuple(y-x for x, y in zip(m[:-1], m[1:], strict=True))

    dest0, dest1 = difference(base0), difference(base1)
    aligned3 = tuple(a.meet(x-center*y) for a, x, y in zip(m3, base0, base1, strict=True))
    aligned4 = tuple(a.meet(x-center*y).meet(b)
                     for a, x, y, b in zip(m4, dest0, dest1, difference(aligned3), strict=True))

    def k(m):
        return tuple((m[0]-m[i+2]).by(60//(i+2))
                     - gamma*(m[0]-m[i+1]).by(60//(i+1)) for i in range(4))

    def n(m):
        return tuple(m[i+1]-gamma*m[i] for i in range(4))

    k0, k1, n0, n1 = k(base0), k(base1), n(dest0), n(dest1)
    center_k, center_n = k(m3), n(m4)
    check_k = tuple(a.meet(x-center*y) for a, x, y in zip(center_k, k0, k1, strict=True))
    check_n = tuple(a.meet(x-center*y) for a, x, y in zip(center_n, n0, n1, strict=True))
    return (k0, k1, n0, n1), (center_k, k1, center_n, n1), aligned4, check_k, check_n


def laplace(p, columns):
    a, b, c, d = columns
    terms = []
    for i, j in combinations(range(4), 2):
        k, l = [t for t in range(4) if t not in (i, j)]
        t = (a[i]*b[j]-a[j]*b[i])*(c[k]*d[l]-c[l]*d[k])
        terms.append(t.by(-1) if (i+j+1) % 2 else t)
    return p["total"](terms)


def permutation_det(p, columns):
    plus, minus = [], []
    for perm in permutations(range(4)):
        t = p["prod"](columns[j][perm[j]] for j in range(4))
        odd = sum(perm[i] > perm[j] for i in range(4) for j in range(i+1, 4)) % 2
        (minus if odd else plus).append(t)
    return p["total"](plus) - p["total"](minus)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--pencil-proof", type=Path, required=True)
    args = parser.parse_args()
    p, c, w, m3, m4 = ingress(args.repo, args.pencil_proof)
    m0, base_reads = one_base_moment(p, c, w)
    raw, centered, aligned4, checked_k, checked_n = columns(c, m3, m4, m0)
    da, db = laplace(p, raw), permutation_det(p, centered)
    answer = da.meet(db)
    need(p["CT"]["divide"] == 0 and p["NOPS"] <= CAP["interval_ops"],
         "zero rational-division, fixed four-column ledger")
    out = {
        "status": ("NONZERO_MOVABLE_RAW12_H3_PENCIL"
                   if answer.sign() else "SIGN_UNSEPARATED_NO_OBSTRUCTION"),
        "scope": ("fixed forward fold truthful through five; guarded distinct/off-contact suffix, "
                  "with actual last-live anchor among raws18/19; raw12 and raw14 genuinely free"),
        "not_claimed": "no obstruction in a different contact, coincident or late-anchorless chart",
        "endpoint_scale": "2^-768",
        "base_moment_scale": 60,
        "column_scales": [3600, 3600, 60, 60],
        "determinant_scale": 60**6,
        "determinant": answer.enc(),
        "sign": answer.sign(),
        "independent_determinants": [x.enc() for x in (da, db)],
        "base_moment_M0": m0.enc(),
        "independent_base_moment_reads": [x.enc() for x in base_reads],
        "raw_columns": [[x.enc() for x in col] for col in raw],
        "centered_h4_moment_matches": [x.enc() for x in aligned4],
        "centered_k_matches": [x.enc() for x in checked_k],
        "centered_n_matches": [x.enc() for x in checked_n],
        "original_scalar_visits": VISITS,
        "inputs": PIN,
        "proof_sha256": PROOF,
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "caps": CAP,
        "counts": p["CT"],
        "total_ops": p["NOPS"],
        "maximum_register_bits": p["PEAK"],
    }
    output = json.dumps(out, sort_keys=True, separators=(",", ":"))
    need(len(output.encode("utf-8")) <= CAP["receipt_bytes"], "bounded single-pencil receipt")
    print(output)


if __name__ == "__main__":
    main()
