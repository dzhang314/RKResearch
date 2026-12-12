#!/usr/bin/env python3
"""Activate exactly one checked-interface c3 polar coordinate per invocation.

Reuse the immutable strict activation's signed left-W check, its two
lower helper modules, the paid power reads and the existing packed replay.
Do not run any previous main function or emit any previous coordinate.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
STRICT_DIR = "ai-generated/research/sdirk8-w0-c3a-native-coordinate/"
STRICT_DRIVER = STRICT_DIR + "exact-w0-c3a.py"
STRICT_SHA = "58724b4e5f2967f1fe9f07d97cb02b0a1c61def06831b5febe49eb646781c59c"
STRICT_RECEIPT = STRICT_DIR + "receipt.json"
STRICT_RECEIPT_SHA = "4c563359c34d3ca32dbac882588b6bb68e7384afb873775afec7a9bd19f7a1bd"
STRICT_DATA_SHA = "45858a108c53bba9cd0b6e2e7718cdd5b201477c499df6493372dfdd921f6621"
PROJECTION_BANK_SHA = "985659135b333a50399a8842a46d883bf7a5ffa82ad3b8458a2dd29551a4313b"
SELECTORS = {
    "c3b": ("mass", "C3Mass", NS+"R0MassPolarBank",
            "7d85ac5e71dd2caed27bdb0335028cc8ab1d3085eeebf478a7eaea6becfea582"),
    "c3c": ("clock", "C3Clock", NS+"R0ClockPolarBank",
            "fb5cf0a0c4815218939dbcb8fa75e785064f436edd2a75daedcb411d0f3ee2a4"),
}


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def prior_modules(repo):
    # This is the only bootstrap read before the published pin helper is available.
    path = repo / STRICT_DRIVER
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= 65536,
         "bad immutable strict activation source")
    raw = path.read_bytes()
    need(len(raw) <= 65536 and sha(raw) == STRICT_SHA, "strict activation hash mismatch")
    A = {"__name__":"_rk_w0_c3a_locked_activation", "__file__":str(path)}
    exec(compile(raw,str(path),"exec"),A)
    prior = json.loads(A["pinned_bytes"](repo / STRICT_RECEIPT, STRICT_RECEIPT_SHA))
    need(prior["selector"] == "c3a" and prior["generator_sha256"] == STRICT_SHA and
         prior["lean_sha256"] == STRICT_DATA_SHA and prior["left_kernel"] == "W" and
         (prior["stored_weight_sign"],prior["outer_program_sign"],prior["stock_column_sign"]) ==
         (-1,-1,1), "strict activation ancestry mismatch")
    R,B = A["locked_modules"](repo)
    need(A["NS"] == B["NS"] == NS and prior["locked_c2c_driver_sha256"] == A["DRIVER_SHA"] and
         prior["locked_c2c_receipt_sha256"] == A["PRIOR_RECEIPT_SHA"] and
         prior["locked_c2b_helper_sha256"] == R["H_SHA"] and
         prior["locked_c2b_receipt_sha256"] == R["H_REC_SHA"],
         "lower helper and receipt ancestry mismatch")
    return A,R,B


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--selector", required=True, action="append", choices=tuple(SELECTORS))
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    need(len(args.selector)==1, "exactly one separately approved selector is required")
    selector, = args.selector
    mode,label,marker,marker_sha = SELECTORS[selector]
    out = args.out
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and
         not os.path.lexists(out), "out must be absolute, isolated and absent")
    A,R,B = prior_modules(args.repo)
    need(R["COORDINATE_PINS"][selector] is None and
         R["SLOTS"][selector] == ("W",mode,-1,6,label), "unexpected held polar definition")
    need((B["WL"],B["RAW"],B["N"],B["RADIX_BITS"],B["DEN"]) ==
         (6,42,33,832,449821627807829572516), "unexpected time widths, radix or denominator")
    B["CAPS"] = {**B["CAPS"],"scalar_products":18000}
    pins = dict(B["PINS"])
    extra = {**R["COORDINATE_PINS"]["c2c"],NS+"R0C3LeftWBank":A["C3_BANK"],
             NS+"R0C3ProjectionBank":PROJECTION_BANK_SHA}
    need(not set(pins).intersection(extra), "duplicate symbolic coordinate pin")
    pins.update(extra)
    need(len(pins)==25 and pins[marker]==marker_sha, "polar stock marker pin mismatch")
    files = {n:B["pin"](args.repo/(B["PREFIX"]+n+".lean"),h) for n,h in pins.items()}

    A["check_actual_left"](R,B)
    primary, marked = R["short_weights"](B,"W",mode,6)
    # Distinct factorial recurrence and pushed exterior products. This
    # compares all 16 marked matrix entries and proves the top slot is zero;
    # clock also independently uses m_{i+j+1}-(j+1)*m_{i+j+2}.
    independent = R["direct_weights"](B,"W",mode,6,marked)
    need(primary == independent, "independent selected polar moment weights mismatch")
    need(len(primary)==6 and all(len(row)==2 and
         all(len(limb)==6 and all(abs(x).bit_length()<=46 for x in limb) for limb in row)
         for row in primary), "short projected weight shape or bit cap")
    # Both limbs must change sign: negative stored times negative program
    # is the positive stock column 3. No scale changes at either end.
    weights = [[[-x for x in limb] for limb in row] for row in primary]
    reference = [[[-x for x in limb] for limb in row] for row in independent]
    paid = [B["original_tape"](files[B["JET"]],files[B["INPUT"]])]
    for n,digits,_ in B["POWER_SPEC"]:
        paid.append(B["paid_tape"](files[NS+"W0"+n],n,digits))
    need([len(p[0]) for p in paid] == [19,33,33,33,33,33], "paid remainder dimensions")
    w,dw = B["unshifted_W_rows"](B["PAIR_ROWS"]),B["independent_W_rows"]()
    need(w==dw, "independent right-W cubics differ")
    dp = B["denom_powers"]()
    rem,carry = B["primary_coordinate"](paid,dp,w,weights)
    need(len(rem)==len(carry)==4 and all(len(row)==33 for row in rem) and
         all(len(row)==9 for row in carry), "unexpected remainder/carry widths")
    bounds = B["check_packed"](paid,dp,w,dw,reference,rem,carry)
    need(B["observed"]["exact_divisions"]==80, "unexpected guard division count")
    data = R["emit"](B,selector,label,weights,rem,carry)
    leaf = NS+"W0"+label+"Data.lean"
    order = f"{sha(data)}  {B['PREFIX']}{leaf}\n".encode("ascii")
    receipt_obj = {
        "selector":selector, "scope":"single candidate only; no Lean or determinant",
        "locked_c3a_driver_sha256":STRICT_SHA, "locked_c3a_receipt_sha256":STRICT_RECEIPT_SHA,
        "locked_c2c_driver_sha256":A["DRIVER_SHA"], "locked_c2c_receipt_sha256":A["PRIOR_RECEIPT_SHA"],
        "locked_c2b_helper_sha256":R["H_SHA"], "locked_c2b_receipt_sha256":R["H_REC_SHA"],
        "generator_sha256":sha(Path(__file__).read_bytes()),
        "input_pins":{B["PREFIX"]+n+".lean":h for n,h in pins.items()},
        "stock_marked_matrix_pin":marker_sha, "moment_mode":mode,
        "left_kernel":"W", "left_W_pairs_checked":6, "checked_marked_matrix_entries":16,
        "moment_stencil_checked_slots":[6,2,6], "clock_row_and_column_formula_agree":mode=="clock",
        "stored_weight_sign":-1, "outer_program_sign":-1, "stock_column_sign":1, "left_scale":2,
        "denominator":B["DEN"], "input_denominator_powers":[1,2,3,4,5,6], "right_W_denominator_power":6,
        "time_widths":[6,42,33,9], "radix_exponent":B["RADIX_BITS"], "strict_bound_bits":bounds,
        "caps":B["CAPS"], "observed":B["observed"], "lean_sha256":sha(data), "order_sha256":sha(order),
        "stencil_sha256":sha(json.dumps(weights,separators=(",",":")).encode("ascii")),
    }
    receipt = (json.dumps(receipt_obj,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt)<=B["CAPS"]["output_total_bytes"], "total output byte cap")
    out.mkdir(exist_ok=False)
    for name,val in ((leaf,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as file:
            file.write(val)
    print(json.dumps({"selector":selector,"observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__ == "__main__":
    main()
