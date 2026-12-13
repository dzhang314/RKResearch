#!/usr/bin/env python3
"""Held nonidentity read of the donor-shape coplanarity cubic at old raw12."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

BASE = "ai-generated/research/"
OLD = "erk12-size6-release-fixed-fold/receipt.json"
H4 = "erk12-raw15-19-collision-and-second-host-wedge/"
DATA = H4 + "receipt.json"
H4_PROOF = H4 + "README.md"
HELPER = H4 + "check_raw15_19_wedge.py"
PROOF = "5e7e3e27ae6c9b336674c4d0221390d24a147f292f0229dfc461a9178a9b1c2f"
PIN = {
    OLD: "d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    DATA: "f633a9b9b84f9c5c1474d2c92bbb1099eb04d21c2e3307400bd9bb5a6669a207",
    H4_PROOF: "eaac8a07975605c103d0164345dbc91ba1009f5454a3b01ca67da36856559e88",
    HELPER: "1a56a65555039cbb347e09ea3f87fd9657777632756a772cdde43a9462be6113",
}
CAP = {
    "input_bytes_each": 65536,
    "receipt_bytes": 8192,
    "interval_ops": 160,
    "integer_divisions": 0,
    "register_bits": 4096,
    "external_wall_seconds": 8,
    "external_memory_mib": 128,
}
REPS = (10, 11, 12, 13, 14, 15, 16, 18, 19)


def need(ok, label):
    if not ok:
        raise ArithmeticError(label)


def authenticate(path, wanted):
    with path.open("rb") as f:
        blob = f.read(CAP["input_bytes_each"] + 1)
    need(0 < len(blob) <= CAP["input_bytes_each"]
         and sha256(blob).hexdigest() == wanted, "pinned input: " + str(path))
    return blob


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--shape-proof", required=True, type=Path)
    args = parser.parse_args()
    authenticate(args.shape_proof, PROOF)
    files = {k: authenticate(args.repo / BASE / k, v) for k, v in PIN.items()}
    old, saved = json.loads(files[OLD]), json.loads(files[DATA])
    need(old["endpoint_format"] == "hex endpoints, scaled by 2^-768"
         and old["repeated_group"] == 16 and tuple(z["rep"] for z in old["scalar_groups"]) == REPS
         and saved["status"] == "NONZERO_WEDGE_EXCLUDES_SOLE_NONCOLLIDING_PROJECTED_PARAMETER"
         and saved["endpoint_scale"] == "2^-768"
         and saved["inputs"][OLD] == PIN[OLD] and saved["checker_sha256"] == PIN[HELPER]
         and saved["wedge_proof_sha256"] == PIN[H4_PROOF],
         "the exact original-chart h4 moment array")
    helper = args.repo / BASE / HELPER
    p = {"__name__": "_pinned_interval_primitives_only", "__file__": str(helper)}
    exec(compile(files[HELPER], str(helper), "exec", dont_inherit=True), p)
    need(p["BITS"] == 768 and p["NOPS"] == 0 and tuple(p["REPS"]) == REPS,
         "read-only installation of authenticated interval primitives")
    p["CAP"] = dict(p["CAP"], interval_ops=CAP["interval_ops"],
                    integer_divisions=CAP["integer_divisions"], register_bits=CAP["register_bits"])
    read = p["read"]
    p0 = read(old["scalar_groups"][2]["clock"])
    gamma = read(old["scalar_groups"][6]["clock"])
    unit = p["S"] // 256
    need(222*unit <= p0.lo <= p0.hi <= 223*unit
         and 200*unit <= gamma.lo <= gamma.hi <= 201*unit,
         "old raw12 specialization and fixed raw16/17 bands")
    m = tuple(map(read, saved["joined_hprime_moments_m0_through_m4"]))
    need(len(m) == 5, "five archived h4 moments, no new integration")

    # Two groupings of twelve times the Fubini column, with no divided interval.
    jac = tuple((m[0]-m[k+2]).by(12//(k+2))
                - gamma*(m[0]-m[k+1]).by(12//(k+1)) for k in range(3))
    alt = tuple((p["O"].by(12//(k+2)) - gamma.by(12//(k+1)))*m[0]
                - m[k+2].by(12//(k+2)) + gamma*m[k+1].by(12//(k+1)) for k in range(3))
    join = tuple(a.meet(b) for a, b in zip(jac, alt, strict=True))
    n0, n1, n2, n3 = tuple(m[k+1]-gamma*m[k] for k in range(4))
    a0, a1, a2 = jac
    left = a0*(n2*n2-n1*n3) - a1*(n1*n2-n0*n3) + a2*(n1*n1-n0*n2)
    b0, b1, b2 = alt
    right = ((b0*n2*n2 + b1*n0*n3 + b2*n1*n1)
             - (b0*n1*n3 + b1*n1*n2 + b2*n0*n2))
    ans = left.meet(right)
    need(p["CT"]["divide"] == 0 and p["NOPS"] <= CAP["interval_ops"],
         "bounded zero-division single-specialization ledger")
    out = {
        "status": ("NONZERO_OLD_RAW12_SPECIALIZATION" if ans.sign()
                   else "SIGN_UNSEPARATED_NO_NONIDENTITY_CLAIM"),
        "scope": ("old raw12 only, regular distinct/off-contact/live shape chart with fixed raw13=1 "
                  "and moved raw14/15/18/19; proves general coplanarity polynomial nonidentity if separated"),
        "not_claimed": "no exact cubic degree or numerical real-root/shape/tableau feasibility",
        "endpoint_scale": "2^-768",
        "determinant_scale": 12,
        "p_old": p0.enc(),
        "determinant": ans.enc(),
        "independent_determinants": [z.enc() for z in (left, right)],
        "sign": ans.sign(),
        "columns": [[z.enc() for z in col] for col in (join, (n1, n2, n3), (n0, n1, n2))],
        "inputs": PIN,
        "proof_sha256": PROOF,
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
