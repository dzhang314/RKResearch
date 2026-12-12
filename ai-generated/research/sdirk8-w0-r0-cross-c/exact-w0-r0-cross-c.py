#!/usr/bin/env python3
"""One separately selected C-cross radical limb (c1.a*c2.b - c1.b*c2.a).

Read only four immutable signed tapes. Reuse the locked A helpers without
running an earlier main. Output exact signed remainder and high carry for
one limb; no other cross, column-three tape, dot or target.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
TAIL = "ai-generated/research/sdirk8-w0-r0-cross-a-tail/exact-w0-r0-cross-a-tail.py"
TAIL_SHA = "f321ce53a870bc60b69c47b08d3c3eb8bfab74e102dc04e2f8bc5514f1fc9adb"
PINS = {
    NS+"W0R0CrossBCAssembly": "2f72c6685cbdc2228aa55c5d42b05f5b2202289fe17a233c3697e1e7fe1b8df2",
    NS+"W0R0CrossAPilot": "a33dcb8c5ff9e3f91c559ca86de7854f84c0f7ae19b7710b761455bc3a8a15e0",
    NS+"W0R0TapeAssembly": "e0bea679a742c968113a314e4879cbe04648f7a7cf9917f4a74110a8e6b734e4",
    NS+"TimeCarry": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "IntegerPackedExprEquality": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "IntegerPolyPacking": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "IntegerPolyRootReplay": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    NS+"W0C1StrictData": "71226f6ed99ca9e44fcfedfdec23026efa4ec14b1071f7d0d120ba0daaae4ef0",
    NS+"W0C1MassData": "6dbd58bb3a3b7f929bb7c0efb492046709d70d58f6f7dedc3b878a52ece41e77",
    NS+"W0C2StrictData": "317038d682889560221a603745e08372e4bae348fc01376f66af4d8d60b7e19d",
    NS+"W0C2MassData": "730661df540649a68f2cdd5cb0242086b5128de5caed107fe984f945a89ef8d2",
}
SIGNED_C_SOURCE = ("quadraticR0CrossLimbCheckbase"
                   "quadraticW0C1StrictTapequadraticW0C2MassRemainder"
                   "quadraticW0C1MassTapequadraticW0C2StrictRemainderremhighj")
SELECT = {
    "cross-c-zero": (0, "Zero", 10000, 9710, 565, 970, 976),
    "cross-c-one": (1, "One", 8000, 7768, 561, 968, 974),
    "cross-c-two": (2, "Two", 14000, 13594, 571, 973, 979),
    "cross-c-three": (3, "Three", 12000, 11652, 567, 971, 977),
}
TERMS = {
    0: ((0,0,1),(1,3,-1),(2,2,-1),(3,1,-1),(3,3,-10)),
    1: ((0,1,1),(1,0,1),(2,3,-1),(3,2,-1)),
    2: ((0,2,1),(1,1,1),(2,0,1),(1,3,10),(2,2,10),(3,1,10),(3,3,99)),
    3: ((0,3,1),(1,2,1),(2,1,1),(3,0,1),(2,3,10),(3,2,10)),
}
FOLDS = {0: ((0,1),(4,-1),(6,-10)), 1: ((1,1),(5,-1)),
         2: ((2,1),(4,10),(6,99)), 3: ((3,1),(5,10))}
TIME_WIDTHS = (29,33,28,33,61,33,28)


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def locked(repo):
    path = repo / TAIL
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= 65536,
         "bad immutable A-tail engine")
    raw = path.read_bytes()
    need(len(raw) <= 65536 and sha(raw) == TAIL_SHA, "A-tail engine hash mismatch")
    T = {"__name__":"_rk_w0_r0_cross_c_locked_a_tail", "__file__":str(path)}
    exec(compile(raw,str(path),"exec"),T)
    A,B = T["locked"](repo)
    need(T["NS"] == A["NS"] == B["NS"] == NS and A["PREFIX"] == B["PREFIX"] == PREFIX
         and (A["RAW"],B["RAW"],B["N"],B["RADIX_BITS"]) == (60,60,33,1024)
         and A["TERMS"] == TERMS[0] and all(T["SCALAR_TERMS"][j] == TERMS[j] and
             T["PACKED_RAW_FOLD"][j] == FOLDS[j] for j in (1,2,3))
         and not any(B["observed"].values()), "locked library shape or stencil differs")
    return T,A,B


def plain(A,B,source,label,width):
    old = A["LEFT"]
    A["LEFT"] = width
    try:
        return A["short_tape"](B,source,label)
    finally:
        A["LEFT"] = old


def emit(B,label,i,rem,high):
    return f"""module

public import RKCert.ReviewedNative.{NS}W0R0CrossBCAssembly

@[expose] public section

/-! Data only: signed C cross radical limb {i}, with 33 retained
slots and 28 exact high slots. No comparison asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R0CrossC{label}Base : ℕ := {hex(B["BASE"])}

def quadraticW0R0CrossC{label}Remainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R0CrossC{label}Carry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--selector",required=True,action="append",choices=tuple(SELECT))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(len(args.selector) == 1, "exactly one separately approved C selector is required")
    selector, = args.selector
    i,label,scalar_cap,scalar_count,pack_count,coefficient_bits,norm_bits = SELECT[selector]
    out = args.out
    need(args.repo.is_absolute() and args.repo.is_dir(), "canonical absolute repo required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink()
         and not os.path.lexists(out), "output must be absolute, isolated and absent")
    T,A,B = locked(args.repo)
    need(len(PINS) == 11, "wrong fixed C source pin count")
    files = {k:A["pin"](args.repo/(PREFIX+k+".lean"),h).decode("utf-8") for k,h in PINS.items()}
    fold = B["before"](files[NS+"TimeCarry"],
        "def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
        "def quadraticTapeCarryCheck")
    need(fold == T["FOLD_SOURCE"], "stock quartic fold text mismatch")
    sign = B["before"](files[NS+"W0R0CrossBCAssembly"],
        "def quadraticW0R0CrossCLimbCheck (j : Fin 4) (base : ℕ) (rem high : IntegerPolyRootReplay.ZP) : Bool :=",
        "variable {R : Type*} [CommRing R]")
    need(sign == SIGNED_C_SOURCE, "stock C orientation or input order changed")

    A["RAW"] = B["RAW"] = 61
    A["TERMS"] = TERMS[i]
    B["CAPS"] = {**B["CAPS"], "scalar_products":scalar_cap, "packed_bits":62464}
    a = plain(A,B,files[NS+"W0C1StrictData"],"Strict",29)
    b = B["paid_tape"](files[NS+"W0C2MassData"],"C2Mass",175)
    c = plain(A,B,files[NS+"W0C1MassData"],"Mass",28)
    d = B["paid_tape"](files[NS+"W0C2StrictData"],"C2Strict",174)
    for tape,width,bits in ((a,29,260),(b,33,700),(c,28,264),(d,33,696)):
        need(len(tape) == 4 and all(len(row) == width for row in tape), "C input width")
        need(all(abs(x).bit_length() <= bits for row in tape for x in row), "C input bit cap")

    rem,high = A["primary"](B,a,b,c,d)
    need(len(rem) == 33 and len(high) == 28 and
         all(abs(y).bit_length() <= coefficient_bits for y in rem+high), "C split width or bit cap")
    if i == 0:
        bound = A["independently_pack"](B,a,b,c,d,rem,high)
    else:
        bound = T["packed_comparison"](B,i,a,b,c,d,rem,high)
    need(bound <= norm_bits, "C syntactic source-plus-target norm cap")
    need((B["observed"]["scalar_products"],B["observed"]["packed_products"],
          B["observed"]["exact_divisions"]) == (scalar_count,pack_count,0), "C fixed operation count")

    data = emit(B,label,i,rem,high)
    leaf = NS+"W0R0CrossC"+label+"Data.lean"
    order = f"{sha(data)}  {PREFIX}{leaf}\n".encode("ascii")
    helpers = {TAIL:TAIL_SHA,T["ENGINE"]:T["ENGINE_SHA"],
               T["ENGINE_RECEIPT"]:T["ENGINE_RECEIPT_SHA"],
               A["HELPER"]:A["HELPER_SHA"],A["HELPER_RECEIPT"]:A["HELPER_RECEIPT_SHA"]}
    need(len(helpers) == 5, "unexpected helper pin count")
    rec = {"selector":selector, "scope":"one signed C cross limb only",
           "generator_sha256":sha(Path(__file__).read_bytes()), "helper_pins":helpers,
           "input_pins":{PREFIX+k+".lean":h for k,h in PINS.items()},
           "signed_expression":"c1.a*c2.b - c1.b*c2.a", "radical_limb":i,
           "raw_radical_fold":FOLDS[i], "time_widths":TIME_WIDTHS, "radix_exponent":1024,
           "coefficient_bound_bits":coefficient_bits, "strict_bound_bits":bound,
           "caps":B["CAPS"], "observed":B["observed"],
           "lean_sha256":sha(data), "order_sha256":sha(order)}
    receipt = (json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt) <= B["CAPS"]["output_total_bytes"], "C output byte cap")
    out.mkdir(exist_ok=False)
    for name,blob in ((leaf,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as f:
            f.write(blob)
    print(json.dumps({"selector":selector,"observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__ == "__main__":
    main()
