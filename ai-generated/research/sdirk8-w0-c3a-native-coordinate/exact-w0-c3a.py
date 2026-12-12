#!/usr/bin/env python3
"""Activate only c3.a of the published W-right coordinate library.

Both old drivers are loaded at their immutable hashes under non-main names.
Neither old replay runs. Only newly selected signed c3.a data can be emitted.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

PKT = "ai-generated/research/sdirk8-w0-c2c-native-coordinate/"
DRIVER = PKT + "exact-w0-right-coordinate.py"
DRIVER_SHA = "8686fc429674dc3a5094c7fde179733e5bd93bda42b2d45c411811740bdec1cd"
PRIOR_RECEIPT = PKT + "receipt.json"
PRIOR_RECEIPT_SHA = "17ce0d86c5a5e6f0b6960fab178d3cdce69b9fe4bc8bbfff51ad35f6aad0dc28"
NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
C3_BANK = "8834d6e45dcca00e2c3e2b7cf955cd355831641787e1f5f9d63440fdfd3f6d9e"


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pinned_bytes(p, digest):
    need(p.is_file() and not p.is_symlink() and p.stat().st_size <= 64*1024,
         f"bad immutable input {p}")
    raw = p.read_bytes()
    need(len(raw) <= 64*1024 and sha(raw) == digest, f"immutable hash mismatch {p}")
    return raw


def locked_modules(repo):
    path = repo / DRIVER
    raw = pinned_bytes(path, DRIVER_SHA)
    previous = json.loads(pinned_bytes(repo / PRIOR_RECEIPT, PRIOR_RECEIPT_SHA))
    need(previous["selector"] == "c2c" and previous["generator_sha256"] == DRIVER_SHA,
         "locked c2.c publication provenance mismatch")
    R = {"__name__":"_rk_w0_c2c_locked_helpers", "__file__":str(path)}
    exec(compile(raw,str(path),"exec"),R)
    need(R["COORDINATE_PINS"]["c3a"] is None and
         R["SLOTS"]["c3a"] == ("W","strict",-1,7,"C3Strict"),
         "unexpected held c3.a configuration")
    B = R["locked_helpers"](repo)
    need(B["CAPS"] == {"input_file_bytes":65536,"output_total_bytes":65536,
                       "scalar_products":17000,"packed_products":2400,"exact_divisions":80,
                       "scalar_bits":800,"packed_bits":35008},
         "unexpected helper limits")
    need(previous["helper_sha256"] == R["H_SHA"] and previous["helper_receipt_sha256"] == R["H_REC_SHA"],
         "mismatched lower published helper")
    return R,B


def check_actual_left(R,B):
    # Independently compare all six actual rearHop/rearHead pairs
    # with the small left-W stencil before touching the time tapes.
    w,r,s = R["direct_vectors"](B,"W")
    mul, guard, total = (B[k] for k in ("mul","guard","total"))
    need(s == 1, "unexpected left W scale")

    def multiply(x,y):
        a,b = x
        c,d = y
        return (total((mul(a,c),mul(2,mul(b,d)))),total((mul(a,d),mul(b,c))))

    for k,(i,j) in enumerate(B["PAIRS"]):
        ea,a = w[i]
        eb,b = r[j]
        ec,c = w[j]
        ed,d = r[i]
        ab,cd = multiply(a,b),multiply(c,d)
        e = B["SHIFT"][k]
        need((not any(ab) or ea+eb == e) and (not any(cd) or ec+ed == e),
             f"actual left W pair shift {k}")
        need(tuple(guard(x-y) for x,y in zip(ab,cd)) == R["LEFT_W"][k],
             f"actual left W pair coefficient {k}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--selector", required=True, choices=("c3a",))
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    out = args.out
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and
         not os.path.lexists(out), "out must be absolute, isolated and absent")
    R,B = locked_modules(args.repo)
    left,mode,sign,width,label = R["SLOTS"][args.selector]
    need((left,mode,sign,width,label) == ("W","strict",-1,7,"C3Strict"),
         "only c3.a and its signed convention are authorized")
    B["WL"], B["RAW"] = 7,43
    B["CAPS"] = {**B["CAPS"], "scalar_products":19000, "packed_bits":35840}
    need((B["N"],B["RADIX_BITS"],B["DEN"]) == (33,832,449821627807829572516),
         "unexpected time width, radix or denominator")
    pins = dict(B["PINS"])
    new = {**R["COORDINATE_PINS"]["c2c"], NS+"R0C3LeftWBank":C3_BANK}
    need(not set(pins).intersection(new), "duplicate coordinate proof pin")
    pins.update(new)
    need(len(pins) == 24, "wrong active ingress count")
    files = {n:B["pin"](args.repo/(B["PREFIX"]+n+".lean"),h) for n,h in pins.items()}

    check_actual_left(R,B)
    p,mark = R["short_weights"](B,left,mode,width)
    q = R["direct_weights"](B,left,mode,width,mark)
    need(p == q, "independent direct strict moment stencil mismatch")
    need(all(abs(a).bit_length() <= 46 for row in p for w in row for a in w),
         "short projected weight bit cap")
    # Positive stock c3.a uses negative left weights in the unchanged
    # negative-outer W packet. This changes only signs, not scales.
    weight = [[[-a for a in w] for w in row] for row in p]
    reference = [[[-a for a in w] for w in row] for row in q]
    paid = [B["original_tape"](files[B["JET"]],files[B["INPUT"]])]
    for n,digits,_ in B["POWER_SPEC"]:
        paid.append(B["paid_tape"](files[B["NS"]+"W0"+n],n,digits))
    need([len(a[0]) for a in paid] == [19,33,33,33,33,33], "paid tape dimensions")
    w,dw = B["unshifted_W_rows"](B["PAIR_ROWS"]),B["independent_W_rows"]()
    need(w == dw, "independent small right W cubic expansion mismatch")
    dp = B["denom_powers"]()
    rem,carry = B["primary_coordinate"](paid,dp,w,weight)
    need(len(rem)==len(carry)==4 and all(len(x)==33 for x in rem) and
         all(len(x)==10 for x in carry), "candidate widths")
    bounds = B["check_packed"](paid,dp,w,dw,reference,rem,carry)
    need(B["observed"]["exact_divisions"] == 80, "unexpected denominator check count")
    data = R["emit"](B,args.selector,label,weight,rem,carry)
    leaf = NS+"W0"+label+"Data.lean"
    order = f"{sha(data)}  {B['PREFIX']}{leaf}\n".encode("ascii")
    receipt_obj = {
        "selector":"c3a", "scope":"single candidate only; no Lean or determinant",
        "left_kernel":"W", "moment_mode":"strict", "stored_weight_sign":-1,
        "outer_program_sign":-1, "stock_column_sign":1, "left_scale":2,
        "input_pins":{B["PREFIX"]+n+".lean":h for n,h in pins.items()},
        "generator_sha256":sha(Path(__file__).read_bytes()),
        "locked_c2c_driver_sha256":DRIVER_SHA, "locked_c2c_receipt_sha256":PRIOR_RECEIPT_SHA,
        "locked_c2b_helper_sha256":R["H_SHA"], "locked_c2b_receipt_sha256":R["H_REC_SHA"],
        "denominator":B["DEN"], "input_denominator_powers":[1,2,3,4,5,6],
        "right_W_denominator_power":6, "time_widths":[7,43,33,10],
        "left_W_pairs_checked":6, "moment_stencil_checked_slots":[6,2,7],
        "radix_exponent":B["RADIX_BITS"], "strict_bound_bits":bounds,
        "caps":B["CAPS"], "observed":B["observed"],
        "lean_sha256":sha(data), "order_sha256":sha(order),
        "stencil_sha256":sha(json.dumps(weight,separators=(",",":")).encode("ascii")),
    }
    receipt = (json.dumps(receipt_obj,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt) <= B["CAPS"]["output_total_bytes"], "output byte cap")
    out.mkdir(exist_ok=False)
    for n,v in ((leaf,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/n).open("xb") as f:
            f.write(v)
    print(json.dumps({"selector":"c3a","observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__ == "__main__":
    main()
