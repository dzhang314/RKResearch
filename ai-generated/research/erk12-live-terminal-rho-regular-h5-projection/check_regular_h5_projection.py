#!/usr/bin/env python3
"""Held one-point exact nonidentity check for the regular live-rho h5-paid chart."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

BASE = "ai-generated/research/"
OLD = "erk12-size6-release-fixed-fold/receipt.json"
H3 = "erk12-late-three-clock-rank-determinant/receipt.json"
M0 = "erk12-movable-raw12-h3-affine-pencil/receipt.json"
HELPER = "erk12-raw15-19-collision-and-second-host-wedge/check_raw15_19_wedge.py"
PARENT = "erk12-live-terminal-rho-second-shift-reuse/README.md"
MANIFEST = "erk12-live-terminal-rho-second-shift-reuse/SHA256SUMS"
PROOF = "eccbeaed9c37d8aba245c6d38d0b19c0efdd710944ff2ee2b78a438535e8f07a"
PIN = {
    OLD: "d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    H3: "b41591110f3fb590bfba4e4f182ba8bdf7fe2d13eab3869f9406c66656b08d64",
    M0: "0e282ba221af904ef46dc0ed7ad688dd0dec7264ee84162618cab5a081b844f7",
    HELPER: "1a56a65555039cbb347e09ea3f87fd9657777632756a772cdde43a9462be6113",
    PARENT: "99383937466a13d3e44bdc35fa0bb602848aeb3ba1a1ad86acd15869d41d4f78",
    MANIFEST: "7ab26d1a6c070ccfc0d668588da91d8e30d9057b1966457783fc494fae1253f6",
}
CAP = {"bytes_each": 65536, "receipt_bytes": 32768, "interval_ops": 1100,
       "integer_divisions": 0, "register_bits": 4096,
       "external_wall_seconds": 8, "external_memory_mib": 128}
REPS = (10, 11, 12, 13, 14, 15, 16, 18, 19)
SIXTY_OVER = (60, 30, 20, 15, 12)


def need(ok, label):
    if not ok:
        raise ArithmeticError(label)


def auth(path, digest):
    with path.open("rb") as f:
        raw = f.read(CAP["bytes_each"] + 1)
    need(0 < len(raw) <= CAP["bytes_each"] and sha256(raw).hexdigest() == digest,
         "pinned file: " + str(path))
    return raw


def ingress(repo, proof):
    auth(proof, PROOF)
    raw = {key: auth(repo / BASE / key, digest) for key, digest in PIN.items()}
    manifest = {name: sha for sha, name in
                (line.split() for line in raw[MANIFEST].decode("ascii").splitlines())}
    need(manifest["README.md"] == PIN[PARENT], "canonical h5 moment proof")
    old, h3, base = map(json.loads, (raw[OLD], raw[H3], raw[M0]))
    need(old["endpoint_format"] == "hex endpoints, scaled by 2^-768"
         and old["repeated_group"] == 16
         and tuple(z["rep"] for z in old["scalar_groups"]) == REPS,
         "old raw12 and fixed raw16/17 identities")
    need(base["status"] == "NONZERO_MOVABLE_RAW12_H3_PENCIL"
         and base["base_moment_scale"] == 60 and base["endpoint_scale"] == "2^-768"
         and base["inputs"][H3] == PIN[H3] and base["inputs"][OLD] == PIN[OLD]
         and h3["status"] == "NONZERO_COMMON_AFFINE_DETERMINANT"
         and h3["endpoint_scale"] == "2^-768"
         and len(h3["joined_m0_to_m5"]) == 6,
         "accepted 60 M0 and six unscaled old h3 moments")
    filename = repo / BASE / HELPER
    a = {"__name__": "_pinned_dyadic_primitives_only", "__file__": str(filename)}
    # This immutable helper has a guarded main. No old wedge ingress or evaluation is called.
    exec(compile(raw[HELPER], str(filename), "exec", dont_inherit=True), a)
    need(a["NOPS"] == 0 and not any(a["CT"].values()) and a["BITS"] == 768
         and a["S"] == 1 << 768, "only the initialized dyadic primitives")
    a["CAP"] = dict(a["CAP"], interval_ops=CAP["interval_ops"],
                    integer_divisions=CAP["integer_divisions"], register_bits=CAP["register_bits"])
    read = a["read"]
    old_p = read(old["scalar_groups"][2]["clock"])
    gamma = read(old["scalar_groups"][6]["clock"])
    need(all(0 <= z.lo <= z.hi <= a["S"] for z in (old_p, gamma)),
         "archived old coordinate and fixed gamma magnitude guards only")
    base_moments = [read(base["base_moment_M0"])]
    for z in map(read, h3["joined_m0_to_m5"]):
        base_moments.append(z.by(60) + old_p * base_moments[-1])
    need(all(-128*a["S"] <= z.lo <= z.hi <= 128*a["S"] for z in base_moments),
         "bounded endpoints of the seven scaled H2 input moments")
    return a, gamma, tuple(base_moments)


def components(a, gamma, m, ordinary):
    # m are 60 times the h3 moments (on one coefficient of the affine p pencil).
    need(len(m) == 6, "exactly moments 0..5")
    mid = a["O"] + gamma

    def weight(x, y, z):
        return mid * y - z - gamma * x

    def prim(r, k):
        return (m[r] - m[r + k + 1]).by(SIXTY_OVER[k])

    J0, J1, J2 = tuple(tuple(prim(r, k) for k in range(5 - r)) for r in (0, 1, 2))
    F = tuple(weight(*J0[i:i+3]) for i in range(3))
    G = tuple(weight(*J1[i:i+3]) for i in range(2))
    H = weight(*J2)
    M = tuple(weight(*m[i:i+3]).by(60) for i in range(4)) if ordinary else ()
    return F, G, H, M


def poly(a):
    Z = a["Z"]
    mul = a["pmul"]

    def add(f, g, minus=False):
        n = max(len(f), len(g))
        f, g = list(f) + [Z] * (n - len(f)), list(g) + [Z] * (n - len(g))
        return [x-y if minus else x+y for x, y in zip(f, g, strict=True)]

    def sub(f, g):
        return add(f, g, True)

    return mul, add, sub


def regular_u_polynomials(a, F, G, H, M):
    mul, add, sub = poly(a)
    d = (F[1], F[0].by(-1))
    s = (F[2], F[1].by(-1))
    w = (G[1], G[0].by(-1))
    L = tuple((M[i+1], M[i].by(-1)) for i in range(3))
    dd, dw, sw = mul(d, d), mul(d, add(s, w)), mul(s, w)
    P = add(sub(mul(dd, L[2]), mul(dw, L[1])), mul(sw, L[0]))
    Q = add(sub(mul(dd, (H,)), mul(dw, (G[0],))), mul(sw, (F[0],)))
    need((len(P), len(Q)) == (4, 3), "padded cubic/quadratic widths")
    return P, Q


def padded_resultant(a, f, g):
    Z, O = a["Z"], a["O"]
    m, n = len(f) - 1, len(g) - 1
    need((m, n) in ((3, 2), (3, 3)), "only two fixed padded Sylvester sizes")
    A = ([([Z] * i + list(reversed(f)) + [Z] * (n - 1 - i)) for i in range(n)]
         + [([Z] * i + list(reversed(g)) + [Z] * (m - 1 - i)) for i in range(m)])
    # Signed row expansion by subsets, no pivot inverses or falling-degree division.
    d = {0: O}
    for row in A:
        out = {}
        for mask, v in d.items():
            if v.zero():
                continue
            for j, x in enumerate(row):
                k = 1 << j
                if mask & k or x.zero():
                    continue
                y = v * x
                dest = mask | k
                accum = out.get(dest, Z)
                out[dest] = accum - y if (mask >> (j + 1)).bit_count() & 1 else accum + y
        d = out
    return d.get((1 << (m + n)) - 1, Z)


def point_nonidentity(a, P, Q):
    p0, p1, p2, p3 = P
    q0, q1, q2 = Q
    q22 = q2 * q2
    e0 = q22 * p0 - q2 * q0 * p2 + q0 * q1 * p3
    e1 = q22 * p1 - q2 * q1 * p2 + (q1 * q1 - q0 * q2) * p3
    norm = q2 * e0 * e0 - q1 * e0 * e1 + q0 * e1 * e1
    det = padded_resultant(a, P, Q)
    common = (q22 * det).meet(norm)
    checked = det.sign() != 0 and q2.sign() != 0 and norm.sign() == det.sign()
    return checked, {
        "formal_specialization_p": 0,
        "physical_candidate": False,
        "status": ("CERTIFIED_BOUNDED_P_PROJECTION" if checked
                   else "UNSEPARATED_NO_P_PROJECTION_CERTIFICATE"),
        "determinant_p_degree_bound": 15,
        "max_real_p_if_certified": 15 if checked else None,
        "P_at_p0_ascending_u": [z.enc() for z in P],
        "Q_at_p0_ascending_u": [z.enc() for z in Q],
        "padded_determinant_p0": det.enc(), "padded_determinant_sign": det.sign(),
        "pseudo_remainder_norm": norm.enc(), "pseudo_remainder_norm_sign": norm.sign(),
        "matched_scaled_norm": common.enc(), "formal_q2_sign": q2.sign(),
    }


def fiber_guard(a, gamma, Mbase, first, Q):
    F0, G0, H0, _ = first
    F1, G1, H1, _ = components(a, gamma, tuple(z.by(-1) for z in Mbase[:-1]), False)
    f0, f1, f2 = tuple(zip(F0, F1, strict=True))
    g0, g1 = tuple(zip(G0, G1, strict=True))
    h = (H0, H1)
    mul, add, sub = poly(a)
    q0 = add(sub(mul(mul(f1, f1), h),
                 mul(mul(add(f2, g1), f1), g0)), mul(mul(f2, g1), f0))
    q2 = mul(f0, sub(mul(f0, h), mul(g0, g0)))
    need(len(q0) == len(q2) == 4, "two padded cubic coefficient polynomials")
    q0[0], q2[0] = q0[0].meet(Q[0]), q2[0].meet(Q[2])
    det = padded_resultant(a, q0, q2)
    checked = det.sign() != 0
    return checked, {
        "status": ("CERTIFIED_NO_IDENTICALLY_ZERO_Q_FIBER" if checked
                   else "UNSEPARATED_NO_FIBER_CERTIFICATE"),
        "Q_u0_ascending_p": [z.enc() for z in q0],
        "Q_u2_ascending_p": [z.enc() for z in q2],
        "padded_fiber_determinant": det.enc(),
        "padded_fiber_sign": det.sign(),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, required=True)
    ap.add_argument("--projection-proof", type=Path, required=True)
    ap.add_argument("--with-fiber-guard", action="store_true")
    args = ap.parse_args()
    a, gamma, Mbase = ingress(args.repo, args.projection_proof)
    first = components(a, gamma, Mbase[1:], True)
    P, Q = regular_u_polynomials(a, *first)
    good_p, projected = point_nonidentity(a, P, Q)
    good_fiber, fibers = (fiber_guard(a, gamma, Mbase, first, Q) if args.with_fiber_guard
                         else (False, {"status": "NOT_REQUESTED"}))
    need(a["CT"]["divide"] == 0 and a["NOPS"] <= CAP["interval_ops"],
         "bounded exact projection ledger")
    out = {
        "scope": "live distinct (raw18,raw19)=(rho,1), h5-paid regular d!=0 necessary projection only",
        "not_claimed": "no real root isolation, physical candidate, tableau, d=0 test or unrestricted bound",
        "endpoint_scale": "2^-768", "moment_scale": 3600,
        "P_and_Q_scale_each": 3600**3, "point_resultant_scale": 3600**15,
        "point_norm_scale": 3600**21, "optional_fiber_resultant_scale": 3600**18,
        "base_moment_count": 7, "new_old_quadrature_visits": 0,
        "finite_p_gate": projected, "optional_fiber_gate": fibers,
        "max_real_regular_pairs_if_both_gates_certified": 30 if good_p and good_fiber else None,
        "inputs": PIN, "proof_sha256": PROOF,
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "caps": CAP, "counts": a["CT"], "total_ops": a["NOPS"], "maximum_register_bits": a["PEAK"],
    }
    output = json.dumps(out, sort_keys=True, separators=(",", ":"))
    need(len(output.encode("utf-8")) <= CAP["receipt_bytes"], "bounded receipt bytes")
    print(output)


if __name__ == "__main__":
    main()
