#!/usr/bin/env python3
"""Held fixed tail-rank determinant; no clock-parameter or prior wedge replay."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

BASE = "ai-generated/research/"
OLD = "erk12-size6-release-fixed-fold/receipt.json"
PRIOR_H = "erk12-raw18-19-zero-release-invariant-gate/receipt.json"
PRIOR_DIR = "erk12-raw15-19-collision-and-second-host-wedge/"
PRIOR = PRIOR_DIR + "receipt.json"
HELPER = PRIOR_DIR + "check_raw15_19_wedge.py"
PROOF = "7a2aca9755e648dbf2d5837891441910baaba24bc62162cbfcc39f387048ceca"
PIN = {
    OLD: "d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    PRIOR_H: "71995b3c0d147117f942dbb093c9fdf92e977901bef9ac2c0ec1b1ff8d6733af",
    PRIOR: "f633a9b9b84f9c5c1474d2c92bbb1099eb04d21c2e3307400bd9bb5a6669a207",
    HELPER: "1a56a65555039cbb347e09ea3f87fd9657777632756a772cdde43a9462be6113",
    PRIOR_DIR + "README.md": "eaac8a07975605c103d0164345dbc91ba1009f5454a3b01ca67da36856559e88",
    "erk12-raw18-19-host-only-erasure-entire-chart/README.md":
        "e9bbb18f0d816d98edacfdefa41db32b8d9912888e2fe1f8538ebb41a7370b57",
    "erk12-size6-release-unary-first-level-hankel/README.md":
        "50f635086f1dd774b6cfaf058d0a1209071181fd4fa6e683e5857ec153e271ed",
    "erk12-raw18-19-symmetric-degree14-projective-reduction/README.md":
        "63d7564e142be30c3d1b50c240105f413e3a599b4ce957ecfe2a06a1ad1595aa",
}
REPS = (10, 11, 12, 13, 14, 15, 16, 18, 19)
DONORS = (10, 11, 12)
VISITS = (13, 14, 15, 16, 18, 19)
CAP = {
    "input_bytes_each": 65536,
    "receipt_bytes": 16384,
    "interval_ops": 640,
    "integer_divisions": 106,
    "register_bits": 4096,
    "integral_degree": 11,
    "old_quadrature_slots": 6,
    "external_wall_seconds": 15,
    "external_memory_mib": 128,
}


def need(condition, label):
    if not condition:
        raise ArithmeticError(label)


def authenticated(path, wanted):
    with path.open("rb") as f:
        data = f.read(CAP["input_bytes_each"] + 1)
    need(0 < len(data) <= CAP["input_bytes_each"] and
         sha256(data).hexdigest() == wanted, "pinned source bytes: " + str(path))
    return data


def primitives(repo):
    # The pinned helper is loaded byte-for-byte under a non-main name.
    # Its previous ingress, candidate, wedge, and main are never called.
    source = repo / BASE / HELPER
    raw = authenticated(source, PIN[HELPER])
    env = {"__name__": "_pinned_tail_interval_primitives", "__file__": str(source)}
    exec(compile(raw, str(source), "exec", dont_inherit=True), env)
    need(env["BITS"] == 768 and env["NOPS"] == 0 and tuple(env["REPS"]) == REPS,
         "load arithmetic primitives only, without the historical run")
    env["CAP"] = dict(env["CAP"], interval_ops=CAP["interval_ops"],
                      integer_divisions=CAP["integer_divisions"],
                      register_bits=CAP["register_bits"], integral_degree=CAP["integral_degree"])
    return env


def ingress(repo, proof_path):
    authenticated(proof_path, PROOF)
    old = saved = old_h = None
    for rel, digest in PIN.items():
        if rel == HELPER:
            continue
        raw = authenticated(repo / BASE / rel, digest)
        if rel == OLD:
            old = json.loads(raw)
        elif rel == PRIOR_H:
            old_h = json.loads(raw)
        elif rel == PRIOR:
            saved = json.loads(raw)
    need(old is not None and old_h is not None and saved is not None, "three archived receipts")
    need(old["endpoint_format"] == "hex endpoints, scaled by 2^-768" and
         old["repeated_group"] == 16 and tuple(x["rep"] for x in old["scalar_groups"]) == REPS,
         "old grouped weights and exact physical suffix order")
    need(saved["status"] == "NONZERO_WEDGE_EXCLUDES_SOLE_NONCOLLIDING_PROJECTED_PARAMETER" and
         saved["endpoint_scale"] == "2^-768" and saved["checker_sha256"] == PIN[HELPER] and
         saved["inputs"]["erk12-size6-release-fixed-fold/receipt.json"] == PIN[OLD] and
         saved["inputs"][PRIOR_H] == PIN[PRIOR_H] and
         saved["wedge_proof_sha256"] == PIN[PRIOR_DIR + "README.md"] and
         old_h["endpoint_scale"] == "2^-768" and
         saved["same_old_Ah_Bh"] == old_h["Ah_Bh_P0_P1_shared"][:2],
         "the paid h5 moment bytes and the paid h4 affine-coefficient bytes share the exact chart")
    p = primitives(repo)
    read = p["read"]
    c = {x["rep"]: read(x["clock"]) for x in old["scalar_groups"]}
    w = {x["rep"]: read(x["weight"]) for x in old["scalar_groups"]}
    c[13] = c[13].meet(p["O"])
    need(all(w[i].sign() != 0 for i in REPS) and (p["O"] - c[19]).sign() != 0,
         "old live singleton and endpoint guards, not current weights")
    need(all(c[i].hi < c[j].lo or c[j].hi < c[i].lo
             for k, i in enumerate(REPS) for j in REPS[k+1:]),
         "the old suffix sites in the cardinal audit are separated")
    ah, bh = map(read, saved["same_old_Ah_Bh"])
    d4, e4 = map(read, saved["affine_wedge_in_u"])
    return p, c, w, (ah, bh), (d4, e4)


def fixed_moments(p, c, w):
    zero, one = p["Z"], p["O"]
    pmul, integrate, prod = p["pmul"], p["integrate"], p["prod"]
    roots = (zero, p["A0"], p["RHO"]) + tuple(c[i] for i in DONORS)
    s, gamma = c[14], c[16]
    h = [one]
    for x in roots:
        h = pmul(h, [x.by(-1), one])
    need(len(h) == 7, "h3 degree six")
    jh = [zero] + [a.div(i + 1) for i, a in enumerate(h)]
    ph = pmul(pmul(jh, [s.by(-1), one]), [gamma.by(-1), one])
    need(len(ph) == 10, "projected primitive true degree nine")
    jd = [integrate([zero] * i + ph) for i in range(3)]
    md = [integrate([zero] * i + h) for i in range(6)]

    # Independent old scalar quadrature on X^i h3; the other five old sites have
    # exact factors (the two weighted forward contacts and three early donors).
    mq = [zero] * 6
    need(len(VISITS) == CAP["old_quadrature_slots"] and
         set(VISITS).isdisjoint(DONORS) and set(VISITS) | set(DONORS) == set(REPS),
         "six old scalar visits and three exact suffix zeros")
    for i in VISITS:
        x = c[i]
        z = w[i] * prod(x - t for t in roots)
        for j in range(6):
            mq[j] = mq[j] + z
            if j < 5:
                z = z * x
    meet_m = [a.meet(b) for a, b in zip(md, mq, strict=True)]
    sum_sg, prod_sg = s + gamma, s * gamma
    jq = [(mq[0] - mq[k+3]).div(k+3)
          - sum_sg * (mq[0] - mq[k+2]).div(k+2)
          + prod_sg * (mq[0] - mq[k+1]).div(k+1) for k in range(3)]
    meet_j = [a.meet(b) for a, b in zip(jd, jq, strict=True)]
    return jd, jq, meet_j, meet_m


def affine3(a, b, j):
    return a*j[2] - b*j[1], b*j[0] - a*j[1]


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("--repo", type=Path, required=True)
    cli.add_argument("--rank-proof", type=Path, required=True)
    args = cli.parse_args()
    p, c, w, (a, b), (d4, e4) = ingress(args.repo, args.rank_proof)
    jd, jq, j, m = fixed_moments(p, c, w)
    direct_d3, direct_e3 = affine3(a, b, jd)
    delta_direct = d4 * direct_e3 - direct_d3 * e4
    delta_expanded = b * (d4 * jq[0] + e4 * jq[1]) - a * (d4 * jq[1] + e4 * jq[2])
    d3, e3 = affine3(a, b, j)
    delta = delta_direct.meet(delta_expanded).meet(d4 * e3 - d3 * e4)
    need(p["NOPS"] <= CAP["interval_ops"] and p["CT"]["divide"] == 106,
         "the fixed one-determinant arithmetic ledger")
    out = {
        "status": ("NONZERO_COMMON_AFFINE_DETERMINANT" if delta.sign() else
                   "SIGN_UNSEPARATED_NO_EXCLUSION"),
        "sign": delta.sign(),
        "scope": ("fixed 20-to-13 forward block/contact support, raws 10-14 and 16/17 fixed; "
                  "truthful size-five ingress, arbitrary raws 15/18/19 with raw19 clock not one"),
        "not_claimed": ("clock-one live late tap exception, moving donors, earlier release, "
                        "or unrestricted ERK12 stage bound"),
        "endpoint_scale": "2^-768",
        "determinant": delta.enc(),
        "independent_determinants": [delta_direct.enc(), delta_expanded.enc()],
        "paid_Z4_coefficients": [d4.enc(), e4.enc()],
        "new_Z3_coefficients": [d3.enc(), e3.enc()],
        "joined_j0_to_j2": [z.enc() for z in j],
        "joined_m0_to_m5": [z.enc() for z in m],
        "old_weight_visits": VISITS,
        "inputs": PIN,
        "proof_sha256": PROOF,
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "caps": CAP,
        "counts": p["CT"],
        "total_ops": p["NOPS"],
        "maximum_register_bits": p["PEAK"],
    }
    data = json.dumps(out, sort_keys=True, separators=(",", ":"))
    need(len(data.encode("utf-8")) <= CAP["receipt_bytes"], "bounded determinant receipt")
    print(data)


if __name__ == "__main__":
    main()
