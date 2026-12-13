#!/usr/bin/env python3
"""Held clock-one tilted split determinant from two paid moment arrays only."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

BASE = "ai-generated/research/"
OLD = "erk12-size6-release-fixed-fold/receipt.json"
TAIL = "erk12-late-three-clock-rank-determinant/receipt.json"
WEDGE = "erk12-raw15-19-collision-and-second-host-wedge/receipt.json"
HELPER = "erk12-raw15-19-collision-and-second-host-wedge/check_raw15_19_wedge.py"
SCALAR = "erk12-clock-one-unique-scalar-rule-and-physical-adjoint/README.md"
SHIFT_PROOF = "be3cc8c79c979302d3a82d10834dbbfe648302bab40a9bf2d1bd21af0ba2fccd"
PIN = {
    OLD: "d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    TAIL: "b41591110f3fb590bfba4e4f182ba8bdf7fe2d13eab3869f9406c66656b08d64",
    WEDGE: "f633a9b9b84f9c5c1474d2c92bbb1099eb04d21c2e3307400bd9bb5a6669a207",
    HELPER: "1a56a65555039cbb347e09ea3f87fd9657777632756a772cdde43a9462be6113",
    SCALAR: "ace66e3fb8ef644ce867553e3648e65717609811ecd7e62b9b4adbcf7aa6d7fb",
}
CAP = {
    "input_bytes_each": 65536,
    "receipt_bytes": 16384,
    "interval_ops": 256,
    "integer_divisions": 25,
    "register_bits": 4096,
    "external_wall_seconds": 10,
    "external_memory_mib": 128,
}
REPS = (10, 11, 12, 13, 14, 15, 16, 18, 19)


def need(b, label):
    if not b:
        raise ArithmeticError(label)


def authenticate(path, digest):
    with path.open("rb") as f:
        data = f.read(CAP["input_bytes_each"] + 1)
    need(0 < len(data) <= CAP["input_bytes_each"] and sha256(data).hexdigest() == digest,
         "pinned input: " + str(path))
    return data


def ingress(repo, proof):
    authenticate(proof, SHIFT_PROOF)
    files = {}
    for rel, digest in PIN.items():
        files[rel] = authenticate(repo / BASE / rel, digest)
    path = repo / BASE / HELPER
    p = {"__name__": "_pinned_interval_primitives", "__file__": str(path)}
    # The immutable helper is loaded verbatim, without its historical main.
    exec(compile(files[HELPER], str(path), "exec", dont_inherit=True), p)
    need(p["NOPS"] == 0 and p["BITS"] == 768 and tuple(p["REPS"]) == REPS,
         "helper must only install outward primitives")
    p["CAP"] = dict(p["CAP"], interval_ops=CAP["interval_ops"],
                    integer_divisions=CAP["integer_divisions"],
                    register_bits=CAP["register_bits"])
    old, tail, wedge = (json.loads(files[key]) for key in (OLD, TAIL, WEDGE))
    need(old["endpoint_format"] == "hex endpoints, scaled by 2^-768"
         and old["repeated_group"] == 16 and tuple(x["rep"] for x in old["scalar_groups"]) == REPS,
         "fixed old physical chart")
    need(tail["status"] == "NONZERO_COMMON_AFFINE_DETERMINANT"
         and wedge["status"] == "NONZERO_WEDGE_EXCLUDES_SOLE_NONCOLLIDING_PROJECTED_PARAMETER"
         and tail["endpoint_scale"] == wedge["endpoint_scale"] == "2^-768"
         and tail["proof_sha256"] == "7a2aca9755e648dbf2d5837891441910baaba24bc62162cbfcc39f387048ceca"
         and wedge["wedge_proof_sha256"] == "eaac8a07975605c103d0164345dbc91ba1009f5454a3b01ca67da36856559e88"
         and tail["inputs"][OLD] == wedge["inputs"][OLD] == PIN[OLD]
         and tail["inputs"][WEDGE] == PIN[WEDGE] and tail["inputs"][HELPER] == PIN[HELPER]
         and wedge["checker_sha256"] == PIN[HELPER],
         "two immutable paid moment arrays in the same original chart")
    read = p["read"]
    s = read(old["scalar_groups"][4]["clock"])
    slice_unit = p["S"] // 256
    need(147*slice_unit <= s.lo <= s.hi <= 148*slice_unit, "old raw14 fixed clock band")
    m3 = tuple(map(read, tail["joined_m0_to_m5"]))
    m4 = tuple(map(read, wedge["joined_hprime_moments_m0_through_m4"]))
    need(len(m3) == 6 and len(m4) == 5, "exact paid widths")
    matched = tuple(m4[k].meet(m3[k+1] - m3[k]) for k in range(5))
    return p, s, m3, m4, matched


def read_a(s, m3, m4):
    # h4=(X-1)h3, h5=(X-s)h4. Here m4 is the separately archived array.
    m5 = tuple(m4[k+1] - s*m4[k] for k in range(4))

    def shifted(m):
        j = tuple((m[0] - m[k]).div(k) for k in range(1, len(m)))
        return tuple(j[i] - j[i+1] for i in range(len(j) - 1))

    f3, b, p = map(shifted, (m3, m4, m5))
    a = tuple(f3[k+1] - s*f3[k] for k in range(3))
    return a, b, p


def read_b(s, m3):
    # Separate grouping: integrate T X^k Jh3 from one merged rational numerator.
    f = tuple(((m3[0]-m3[k+1]).by(k+2) - (m3[0]-m3[k+2]).by(k+1))
              .div(k+1).div(k+2) for k in range(4))
    # J((X-1)h3)=(X-1)Jh3-J(Jh3).
    b0 = (f[1] - f[0]).by(3).div(2)
    b1 = (f[2].by(8) - f[1].by(7) - f[0]).div(6)
    b2 = (f[3].by(15) - f[2].by(13) - f[1] - f[0]).div(12)
    # J((X-s)h4)=(X-s)Jh4-J(Jh4). Fubini with weights T and X T.
    p = (b1.by(3) - b0).div(2) - s*b0
    q = (b2.by(8) - b1 - b0).div(6) - s*b1
    a = tuple(f[k+1] - s*f[k] for k in range(3))
    return a, (b0, b1, b2), (p, q)


def coefficient_det(rows):
    a, b, (p, q) = rows
    c3, e3 = p*a[2] - q*a[1], q*a[0] - p*a[1]
    c4, e4 = p*b[2] - q*b[1], q*b[0] - p*b[1]
    return c4*e3 - c3*e4, (c3, e3), (c4, e4)


def expanded_det(rows):
    a, b, (p, q) = rows
    return ((p*q)*(b[2]*a[0] - a[2]*b[0])
            + (p*p)*(a[2]*b[1] - b[2]*a[1])
            + (q*q)*(a[1]*b[0] - b[1]*a[0]))


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("--repo", type=Path, required=True)
    cli.add_argument("--shift-proof", type=Path, required=True)
    args = cli.parse_args()
    p, s, m3, m4, matched = ingress(args.repo, args.shift_proof)
    left, right = read_a(s, m3, m4), read_b(s, m3)
    joined = tuple(tuple(x.meet(y) for x, y in zip(a, b, strict=True))
                   for a, b in zip(left, right, strict=True))
    det_a = coefficient_det(left)[0]
    det_b = expanded_det(right)
    det_joined, z3, z4 = coefficient_det(joined)
    det = det_a.meet(det_b).meet(det_joined)
    need(p["NOPS"] <= CAP["interval_ops"] and p["CT"]["divide"] == CAP["integer_divisions"],
         "bounded two-arrangement arithmetic ledger")
    out = {
        "status": ("NONZERO_SHIFTED_RANK_EXCLUDES_TWIN_OR_ALIGNED_CLOCK_ONE_ONLY"
                   if det.sign() else "SIGN_UNSEPARATED_NO_EXCLUSION"),
        "scope": "clock-one fixed-prefix size-five branch; physical gamma twins or aligned gamma split only",
        "not_claimed": "no veto of the nonaligned gamma tap channel or either general assignment",
        "endpoint_scale": "2^-768",
        "determinant_Z4const_Z3slope_minus_Z3const_Z4slope": det.enc(),
        "independent_determinants": [det_a.enc(), det_b.enc()],
        "sign": det.sign(),
        "new_Z3_coefficients": [z.enc() for z in z3],
        "new_Z4_coefficients": [z.enc() for z in z4],
        "joined_shifted_rows": [[x.enc() for x in row] for row in joined],
        "h4_orientation_matches": [x.enc() for x in matched],
        "inputs": PIN,
        "shift_proof_sha256": SHIFT_PROOF,
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "caps": CAP,
        "counts": p["CT"],
        "total_ops": p["NOPS"],
        "maximum_register_bits": p["PEAK"],
    }
    output = json.dumps(out, sort_keys=True, separators=(",", ":"))
    need(len(output.encode("utf-8")) <= CAP["receipt_bytes"], "bounded receipt")
    print(output)


if __name__ == "__main__":
    main()
