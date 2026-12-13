#!/usr/bin/env python3
"""Held fixed clock-one scalar obstruction; one paid h4 array, no root reads."""

import argparse
from hashlib import sha256
from math import comb
import json
from pathlib import Path

BASE = "ai-generated/research/"
OLD = "erk12-size6-release-fixed-fold/receipt.json"
DIR4 = "erk12-raw15-19-collision-and-second-host-wedge/"
MOMENTS = DIR4 + "receipt.json"
MOMENT_PROOF = DIR4 + "README.md"
HELPER = DIR4 + "check_raw15_19_wedge.py"
SCALAR = "erk12-clock-one-unique-scalar-rule-and-physical-adjoint/README.md"
SHIFT = "erk12-clock-one-shifted-host-and-split-rank/README.md"
PROOF = "c8290b7ee46e97cfefc8b2ac28754bc15706ae21df9a29534cd48c2440d749eb"
PIN = {
    OLD: "d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    MOMENTS: "f633a9b9b84f9c5c1474d2c92bbb1099eb04d21c2e3307400bd9bb5a6669a207",
    MOMENT_PROOF: "eaac8a07975605c103d0164345dbc91ba1009f5454a3b01ca67da36856559e88",
    HELPER: "1a56a65555039cbb347e09ea3f87fd9657777632756a772cdde43a9462be6113",
    SCALAR: "ace66e3fb8ef644ce867553e3648e65717609811ecd7e62b9b4adbcf7aa6d7fb",
    SHIFT: "be3cc8c79c979302d3a82d10834dbbfe648302bab40a9bf2d1bd21af0ba2fccd",
}
CAP = {
    "input_bytes_each": 65536,
    "receipt_bytes": 16384,
    "interval_ops": 320,
    "integer_divisions": 0,
    "register_bits": 4096,
    "external_wall_seconds": 10,
    "external_memory_mib": 128,
}
REPS = (10, 11, 12, 13, 14, 15, 16, 18, 19)


def need(condition, label):
    if not condition:
        raise ArithmeticError(label)


def authenticate(path, wanted):
    with path.open("rb") as f:
        blob = f.read(CAP["input_bytes_each"] + 1)
    need(0 < len(blob) <= CAP["input_bytes_each"]
         and sha256(blob).hexdigest() == wanted, "pinned input: " + str(path))
    return blob


def ingress(repo, proof):
    authenticate(proof, PROOF)
    files = {rel: authenticate(repo / BASE / rel, digest) for rel, digest in PIN.items()}
    old = json.loads(files[OLD])
    archive = json.loads(files[MOMENTS])
    need(old["endpoint_format"] == "hex endpoints, scaled by 2^-768"
         and old["repeated_group"] == 16 and tuple(a["rep"] for a in old["scalar_groups"]) == REPS,
         "exact old physical site order")
    need(archive["status"] == "NONZERO_WEDGE_EXCLUDES_SOLE_NONCOLLIDING_PROJECTED_PARAMETER"
         and archive["endpoint_scale"] == "2^-768"
         and archive["checker_sha256"] == PIN[HELPER]
         and archive["wedge_proof_sha256"] == PIN[MOMENT_PROOF]
         and archive["inputs"][OLD] == PIN[OLD],
         "the unchanged h4 moment receipt on this exact forward chart")
    helper = repo / BASE / HELPER
    p = {"__name__": "_pinned_only_dyadic_primitives", "__file__": str(helper)}
    exec(compile(files[HELPER], str(helper), "exec", dont_inherit=True), p)
    need(p["NOPS"] == 0 and p["BITS"] == 768 and tuple(p["REPS"]) == REPS,
         "authenticated interval primitive load only")
    p["CAP"] = dict(p["CAP"], interval_ops=CAP["interval_ops"],
                    integer_divisions=CAP["integer_divisions"],
                    register_bits=CAP["register_bits"])
    read = p["read"]
    s, gamma = (read(a["clock"]) for a in old["scalar_groups"] if a["rep"] in (14, 16))
    unit = p["S"] // 256
    need(147*unit <= s.lo <= s.hi <= 148*unit
         and 200*unit <= gamma.lo <= gamma.hi <= 201*unit,
         "fixed raw14 and gamma exact dyadic bands")
    m = tuple(map(read, archive["joined_hprime_moments_m0_through_m4"]))
    need(len(m) == 5, "five paid h4 moments only")
    return p, s, gamma, m


def reflected_rows(p, s, gamma, m):
    total = p["total"]
    x, zeta = p["O"] - gamma, p["O"] - s
    i1, i2, i3, i4 = (total(m[j].by((-1)**j * comb(k, j))
                            for j in range(k+1)) for k in range(1, 5))
    a12 = i3.by(4) - x*i2.by(6)
    a012 = i4.by(3) - x*i3.by(4)
    sum_xz, prod_xz = x + zeta, x*zeta
    b = i4 - sum_xz*i3 + prod_xz*i2
    c = i3 - sum_xz*i2 + prod_xz*i1
    return ((a12, a012), (c, b)), (i1, i2, i3, i4), x


def physical_polynomial_rows(p, s, gamma, m):
    pmul, total = p["pmul"], p["total"]
    one = p["O"]
    t = [one, one.by(-1)]
    t2 = pmul(t, t)
    t3 = pmul(t2, t)
    x = one - gamma
    direct_a12 = pmul(t2, [one.by(4) - x.by(6), one.by(-4)])
    direct_a012 = pmul(t3, [one.by(3) - x.by(4), one.by(-3)])
    donor_roots = pmul([s.by(-1), one], [gamma.by(-1), one])
    direct_c, direct_b = pmul(donor_roots, t), pmul(donor_roots, t2)
    need(len(direct_a12) == len(direct_c) == 4 and
         len(direct_a012) == len(direct_b) == 5, "degrees three/four with no projection overflow")

    def contract(poly):
        return total(coef*m[j] for j, coef in enumerate(poly))

    return ((contract(direct_a12), contract(direct_a012)),
            (contract(direct_c), contract(direct_b)))


def det(rows):
    (a, b), (c, d) = rows
    return a*d - b*c


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("--repo", type=Path, required=True)
    cli.add_argument("--clock-one-proof", type=Path, required=True)
    args = cli.parse_args()
    p, s, gamma, m = ingress(args.repo, args.clock_one_proof)
    time, reflected, x = reflected_rows(p, s, gamma, m)
    physical = physical_polynomial_rows(p, s, gamma, m)
    joined = tuple(tuple(a.meet(b) for a, b in zip(left, right, strict=True))
                   for left, right in zip(time, physical, strict=True))
    det_time, det_poly = det(time), det(physical)
    _, i2, i3, i4 = reflected
    c, b = time[1]
    expanded = i3.by(4)*(b + x*c) - x*i2.by(6)*b - i4.by(3)*c
    answer = det_time.meet(det_poly).meet(det(joined)).meet(expanded)
    need(p["NOPS"] <= CAP["interval_ops"] and p["CT"]["divide"] == 0,
         "bounded, division-free integer-scaled determinant ledger")
    out = {
        "status": ("NONZERO_FIXED_CLOCK_ONE_SCALAR_VETO" if answer.sign()
                   else "SIGN_UNSEPARATED_NO_EXCLUSION"),
        "scope": ("fixed forward block and weighted contact support, truthful through size five, "
                  "raws 10-14 and 16/17 fixed, raw19 clock one, any raws 15/18 and physical splits"),
        "not_claimed": "no early-release, moving-donor or unrestricted ERK12 stage bound",
        "endpoint_scale": "2^-768",
        "determinant_scale": 12,
        "determinant": answer.enc(),
        "path_determinants": [d.enc() for d in (det_time, det_poly, expanded)],
        "sign": answer.sign(),
        "joined_rows": [[entry.enc() for entry in row] for row in joined],
        "reflected_I1_to_I4": [entry.enc() for entry in reflected],
        "inputs": PIN,
        "proof_sha256": PROOF,
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "caps": CAP,
        "counts": p["CT"],
        "total_ops": p["NOPS"],
        "maximum_register_bits": p["PEAK"],
    }
    result = json.dumps(out, sort_keys=True, separators=(",", ":"))
    need(len(result.encode("utf-8")) <= CAP["receipt_bytes"], "bounded receipt")
    print(result)


if __name__ == "__main__":
    main()
