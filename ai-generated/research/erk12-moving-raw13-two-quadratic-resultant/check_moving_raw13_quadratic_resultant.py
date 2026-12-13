#!/usr/bin/env python3
"""Held fixed quadratic resultant for moving raw12 and raw13 together."""

import argparse
from hashlib import sha256
from itertools import combinations, permutations
import json
from pathlib import Path

BASE = "ai-generated/research/"
OLD = "erk12-size6-release-fixed-fold/receipt.json"
H3 = "erk12-late-three-clock-rank-determinant/receipt.json"
H4 = "erk12-raw15-19-collision-and-second-host-wedge/receipt.json"
HELPER = "erk12-raw15-19-collision-and-second-host-wedge/check_raw15_19_wedge.py"
PRIOR_DIR = "erk12-movable-raw12-h3-affine-pencil/"
PRIOR = PRIOR_DIR + "receipt.json"
MANIFEST = PRIOR_DIR + "SHA256SUMS"
PRIOR_PROOF = PRIOR_DIR + "written-h3-pencil.md"
PROOF = "1f7e8519d4a5cdec4ad5d48fdc08863deff2249fd488d7f7a5f5b5ee4b857cbc"
PIN = {
    OLD: "d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    H3: "b41591110f3fb590bfba4e4f182ba8bdf7fe2d13eab3869f9406c66656b08d64",
    HELPER: "1a56a65555039cbb347e09ea3f87fd9657777632756a772cdde43a9462be6113",
    PRIOR: "0e282ba221af904ef46dc0ed7ad688dd0dec7264ee84162618cab5a081b844f7",
    MANIFEST: "555559d65dc16d2dc9306487b0e6f9d1380528048e88f48d916e9f9612fa9fdb",
    PRIOR_PROOF: "4193d1096368f0fa62b393dab6a3abef2e8d0f1694ef1568ee47c8ba3d131ce8",
}
PRIOR_CHECKER = "52b45eef8511ce5154118edae4da15d06292437660992dd5a4956978f9e1f259"
PRIOR_H4 = "f633a9b9b84f9c5c1474d2c92bbb1099eb04d21c2e3307400bd9bb5a6669a207"
REPS = (10, 11, 12, 13, 14, 15, 16, 18, 19)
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


def authenticate(path, digest):
    with path.open("rb") as f:
        blob = f.read(CAP["input_bytes_each"] + 1)
    need(0 < len(blob) <= CAP["input_bytes_each"] and sha256(blob).hexdigest() == digest,
         "pinned input: " + str(path))
    return blob


def ingress(repo, proof):
    authenticate(proof, PROOF)
    inputs = {k: authenticate(repo / BASE / k, digest) for k, digest in PIN.items()}
    locked = dict(tuple(reversed(line.split())) for line in inputs[MANIFEST].decode("ascii").splitlines())
    need(locked["receipt.json"] == PIN[PRIOR]
         and locked["written-h3-pencil.md"] == PIN[PRIOR_PROOF]
         and locked["check_movable_p_h3_pencil.py"] == PRIOR_CHECKER,
         "accepted old basis manifest and exact receipt pin")
    old, h3, prior = map(json.loads, (inputs[OLD], inputs[H3], inputs[PRIOR]))
    need(old["endpoint_format"] == "hex endpoints, scaled by 2^-768" and old["repeated_group"] == 16
         and tuple(x["rep"] for x in old["scalar_groups"]) == REPS,
         "literal reference raw12 and fixed pooled gamma order")
    need(h3["status"] == "NONZERO_COMMON_AFFINE_DETERMINANT" and h3["endpoint_scale"] == "2^-768"
         and h3["inputs"][OLD] == PIN[OLD] and h3["inputs"][H4] == PRIOR_H4
         and prior["status"] == "NONZERO_MOVABLE_RAW12_H3_PENCIL" and prior["sign"] == -1
         and prior["endpoint_scale"] == "2^-768" and prior["base_moment_scale"] == 60
         and prior["column_scales"] == [3600, 3600, 60, 60] and prior["determinant_scale"] == 60**6
         and prior["proof_sha256"] == PIN[PRIOR_PROOF] and prior["checker_sha256"] == PRIOR_CHECKER
         and prior["inputs"][OLD] == PIN[OLD] and prior["inputs"][H3] == PIN[H3]
         and prior["inputs"][H4] == PRIOR_H4 and prior["inputs"][HELPER] == PIN[HELPER],
         "the old invertible basis, fixed column scales and authentic base moment")
    helper = repo / BASE / HELPER
    p = {"__name__": "_pinned_interval_primitives_only", "__file__": str(helper)}
    exec(compile(inputs[HELPER], str(helper), "exec", dont_inherit=True), p)
    need(p["NOPS"] == 0 and p["BITS"] == 768 and tuple(p["REPS"]) == REPS,
         "old program main was not invoked")
    p["CAP"] = dict(p["CAP"], interval_ops=CAP["interval_ops"],
                    integer_divisions=CAP["integer_divisions"], register_bits=CAP["register_bits"])
    read = p["read"]
    p_old = read(old["scalar_groups"][2]["clock"])
    gamma = read(old["scalar_groups"][6]["clock"])
    unit = p["S"] // 256
    need(222*unit <= p_old.lo <= p_old.hi <= 223*unit
         and 200*unit <= gamma.lo <= gamma.hi <= 201*unit,
         "old raw12 center and fixed gamma bands")
    basis = tuple(tuple(map(read, col)) for col in prior["raw_columns"])
    d = read(prior["determinant"])
    base = read(prior["base_moment_M0"])
    old_h3 = tuple(read(a).by(60) for a in h3["joined_m0_to_m5"])
    need(len(basis) == 4 and all(len(col) == 4 for col in basis)
         and d.sign() == -1 and len(old_h3) == 6, "paid columns, negative basis determinant and widths")
    return p, p_old, gamma, basis, d, base, old_h3


def laplace(p, columns):
    a, b, c, d = columns
    terms = []
    for i, j in combinations(range(4), 2):
        k, l = [t for t in range(4) if t not in (i, j)]
        term = (a[i]*b[j]-a[j]*b[i])*(c[k]*d[l]-c[l]*d[k])
        terms.append(term.by(-1) if (i+j+1) % 2 else term)
    return p["total"](terms)


def replacement_det(p, basis, index, col):
    new = list(basis)
    new[index] = col
    return laplace(p, new)


def permutation_det(p, rows):
    plus, minus = [], []
    for indices in permutations(range(4)):
        if any(rows[i][indices[i]].zero() for i in range(4)):
            continue
        term = p["prod"](rows[i][indices[i]] for i in range(4))
        parity = sum(indices[i] > indices[j] for i in range(4) for j in range(i+1, 4)) % 2
        (minus if parity else plus).append(term)
    return p["total"](plus) - p["total"](minus)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--moving-raw13-proof", type=Path, required=True)
    args = parser.parse_args()
    p, p_old, gamma, basis, d, base, old_h3 = ingress(args.repo, args.moving_raw13_proof)
    M = [base]
    for a in old_h3:
        M.append(a + p_old*M[-1])
    L0 = tuple(M[i+2]-gamma*M[i+1] for i in range(4))
    L1 = tuple(M[i+1]-gamma*M[i] for i in range(4))
    a = tuple(replacement_det(p, basis, i, L0) for i in range(4))
    b = tuple(replacement_det(p, basis, i, L1) for i in range(4))
    f = (a[1], a[0]-b[1], b[0].by(-1))
    g = (a[3], a[2]-b[3], b[2].by(-1))
    zero = p["Z"]
    rows = (f + (zero,), (zero,) + f, g + (zero,), (zero,) + g)
    determinant = permutation_det(p, rows)
    fm = f[2]*g[0] - f[0]*g[2]
    fhi = f[2]*g[1] - f[1]*g[2]
    flo = f[1]*g[0] - f[0]*g[1]
    expanded = fm*fm-fhi*flo
    result = determinant.meet(expanded)
    need(p["NOPS"] <= CAP["interval_ops"] and p["CT"]["divide"] == 0,
         "fixed eight-minor, one-resultant ledger")
    status = ("NONZERO_MOVING_RAW13_QUADRATIC_RESULTANT" if result.sign()
              else ("EXACT_ZERO_PADDED_RESULTANT_NO_FINITE_ROOT_CLAIM" if result.zero()
                    else "SIGN_UNSEPARATED_NO_IDENTITY_OR_ROOT_CLAIM"))
    out = {
        "status": status,
        "scope": ("guarded distinct/off-contact truthful-through-five chart with raw12 and raw13 moving "
                  "and an ordinary live late anchor whose clock is not one"),
        "not_claimed": "no veto of a missing anchor, distinct clock one, collision/contact or unrestricted ERK12",
        "endpoint_scale": "2^-768",
        "basis_determinant_paid": d.enc(),
        "column_scales_of_paid_basis": [3600, 3600, 60, 60],
        "L_columns_scale": 60,
        "L_columns": [[z.enc() for z in col] for col in (L0,L1)],
        "cramer_a": [z.enc() for z in a],
        "cramer_b": [z.enc() for z in b],
        "f_ascending": [z.enc() for z in f],
        "g_ascending": [z.enc() for z in g],
        "coefficient_signs": [[z.sign() for z in row] for row in (f,g)],
        "coefficient_exact_zero": [[z.zero() for z in row] for row in (f,g)],
        "resultant": result.enc(),
        "independent_resultants": [z.enc() for z in (determinant, expanded)],
        "sign": result.sign(),
        "inputs": PIN,
        "proof_sha256": PROOF,
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "caps": CAP,
        "counts": p["CT"],
        "total_ops": p["NOPS"],
        "maximum_register_bits": p["PEAK"],
    }
    result_text = json.dumps(out, sort_keys=True, separators=(",", ":"))
    need(len(result_text.encode("utf-8")) <= CAP["receipt_bytes"], "one bounded receipt")
    print(result_text)


if __name__ == "__main__":
    main()
