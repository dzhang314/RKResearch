#!/usr/bin/env python3
"""One selected exact c1 polar packet using the immutable c1.a engine.

No previous main runs. Read only the chosen c3 negative short weights
and the original P1 input. The exact integer outputs have 28 slots,
no time carry, no high power input and no determinant.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
STRICT = "ai-generated/research/sdirk8-w0-c1a-native-coordinate/"
STRICT_DRIVER = STRICT+"exact-w0-c1a-activate.py"
STRICT_SHA = "2da07901817caf53ceae8a64c42d72d56165da14581dd72589b480f9e1e2dd78"
STRICT_RECEIPT = STRICT+"receipt.json"
STRICT_RECEIPT_SHA = "127c85e14a44690dbfceb4f941eabe1e22a69e3cb8f8c7ba18798b0fa5920091"
STRICT_DATA_SHA = "71226f6ed99ca9e44fcfedfdec23026efa4ec14b1071f7d0d120ba0daaae4ef0"
POLAR = "ai-generated/research/sdirk8-w0-c3-polar-native-coordinates/"
POLAR_DRIVER_SHA = "1646052f8e0b57155095ca680ee29a7bf5d5446ce9c9bb877b1653140a249c40"
POLAR_REUSE_SHA = "23b29cda58cc4912996f8ad7cc95aa69a60bfdc66975d4077d4649bf0d1596cc"
SELECT = {
    "c1b": ("mass","Mass","c3b",
            "377f26c3c0fc378f8d53515a90db854f510098ef8cec025af80b24cc177229ab",
            "8480937b559b85b2a7a5318b6c0ec3aeb6ced6da6b9b995451df9d582a2e042a",
            "e0897d3fd722e5866374986084a115a456c05a25a31a77760daadd00f5d257b4"),
    "c1c": ("clock","Clock","c3c",
            "1f02c41fe37a302d1f63ad1034697d7231b65b8731ad8aadeb91f393eebee4c5",
            "200142355c7d781995a7493d79b4f2ed3241bad24ddfcae3b3bc5cba3ed0f5a9",
            "1dbed136c2c50e38eb4922a3d093c2d5c605ebf843ce7228a9bd74ac0182ca1b"),
}
STRICT_ONLY = (NS+"W0C1StrictWeightsReuse",NS+"W0C3StrictData",NS+"W0C3StrictWeightsRead")


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def trusted_engine(repo):
    path = repo / STRICT_DRIVER
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=65536,
         "bad immutable strict engine source")
    raw = path.read_bytes()
    need(len(raw)<=65536 and sha(raw)==STRICT_SHA,"immutable strict engine hash mismatch")
    A = {"__name__":"_rk_w0_c1a_locked_engine","__file__":str(path)}
    exec(compile(raw,str(path),"exec"),A)
    receipt = json.loads(A["pinned_bytes"](repo / STRICT_RECEIPT,STRICT_RECEIPT_SHA))
    need(receipt["selector"]=="c1a" and receipt["generator_sha256"]==STRICT_SHA and
         receipt["lean_sha256"]==STRICT_DATA_SHA and receipt["carry_slots"]==0 and
         receipt["caps"]==A["CAPS"] and receipt["widths"]==[19,7,29] and
         (receipt["stored_weight_sign"],receipt["outer_program_sign"],receipt["stock_column_sign"])==(-1,1,-1),
         "immutable strict endpoint ancestry mismatch")
    B = A["helpers"](repo)
    need(A["NS"]==NS and len(A["PINS"])==15 and
         (A["RAW"],A["INPUT_WIDTH"],A["WEIGHT_WIDTH"],A["RADIX_BITS"],A["DEN"])==
         (29,19,7,384,449821627807829572516) and not any(B["observed"].values()) and
         (B["RAW"],B["RADIX_BITS"],B["CAPS"])==(29,384,A["CAPS"]),
         "unexpected strict engine shape")
    return A,B


def emit(B, selector, mode, label, tape):
    atom = B["fmt_vec"](B["fmt_list"](row) for row in tape)
    return f"""module

public import RKCert.ReviewedNative.{NS}TimeCarry

@[expose] public section

/-! Data only: four plain exact signed {selector} tapes.
The existing negative C3 {mode} weights are not repeated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0C1{label}Base : ℕ := {hex(B["BASE"])}

def quadraticW0C1{label}Tape : QuadraticTimeTapes :=
  {atom}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--selector",required=True,action="append",choices=tuple(SELECT))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(len(args.selector)==1,"one separately approved polar selector is required")
    selector, = args.selector
    mode,label,old_selector,old_rec_sha,old_data_sha,old_fit_sha = SELECT[selector]
    out = args.out
    need(args.repo.is_absolute() and args.repo.is_dir(),"canonical absolute repo required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and
         not os.path.lexists(out),"output must be absolute, isolated and absent")
    A,B = trusted_engine(args.repo)
    weight_receipt = json.loads(A["pinned_bytes"](args.repo/(POLAR+old_selector+".receipt.json"),old_rec_sha))
    need(weight_receipt["selector"]==old_selector and weight_receipt["moment_mode"]==mode and
         weight_receipt["generator_sha256"]==POLAR_DRIVER_SHA and
         weight_receipt["lean_sha256"]==old_data_sha and
         weight_receipt["moment_stencil_checked_slots"]==[6,2,6] and
         (weight_receipt["stored_weight_sign"],weight_receipt["outer_program_sign"],
          weight_receipt["stock_column_sign"])==(-1,-1,1),"selected weight ancestry mismatch")
    pins = dict(A["PINS"])
    need(all(k in pins for k in STRICT_ONLY),"unrecognized strict-only pins")
    for k in STRICT_ONLY:
        del pins[k]
    extra = {NS+"W0C1PolarWeightsReuse":POLAR_REUSE_SHA,
             NS+"W0C3"+label+"Data":old_data_sha, NS+"W0C3"+label+"Fit":old_fit_sha}
    need(not pins.keys() & extra.keys(),"duplicate active source pin")
    pins.update(extra)
    need(len(pins)==15,"wrong selected Lean pin count")
    files = {k:A["pinned_bytes"](args.repo/(A["PREFIX"]+k+".lean"),h).decode("utf-8")
             for k,h in pins.items()}
    actual = B["before"](files[NS+"R0JPacket"],"def quadraticC1AffineCoeffs : Fin 6→ℤ×ℤ :=",
                        "def quadraticC1JExpr")
    need(actual=="!["+",".join(f"({a},{b})" for a,b in A["AFFINE"])+"]","stock J affine shape mismatch")

    # Restrict local namespaces only. The already published strict
    # sources and their checked limits are not edited or rerun.
    A["RAW"] = B["RAW"] = 28
    B["CAPS"] = {**B["CAPS"],"scalar_products":7000,"packed_bits":10880}
    w = A["paid_weights"](B,files[NS+"W0C3"+label+"Data"],"C3"+label,6)
    p1 = B["original_tape"](files[NS+"JetLiteral"],files[NS+"W0TapeInput"])
    need(len(p1)==4 and all(len(row)==19 for row in p1),"bad canonical P1 width")
    tape = A["primary"](B,p1,w)
    need(len(tape)==4 and all(len(row)==28 for row in tape),"bad exact target width")
    # Reuse the independent shifted stock baseHop/reducedClock wedge
    # and radical fold of the strict engine. No moment refit or carry.
    bounds = A["exact_compare"](B,p1,w,tape)
    need(B["observed"]["exact_divisions"]==72,"unexpected denominator division count")
    data = emit(B,selector,mode,label,tape)
    leaf = NS+"W0C1"+label+"Data.lean"
    order = f"{sha(data)}  {A['PREFIX']}{leaf}\n".encode("ascii")
    receipt = {
        "selector":selector,"scope":"one exact candidate only; no Lean, time carry, or determinant",
        "generator_sha256":sha(Path(__file__).read_bytes()),"locked_strict_driver_sha256":STRICT_SHA,
        "locked_strict_receipt_sha256":STRICT_RECEIPT_SHA,"locked_c2b_helper_sha256":A["HELPER_SHA"],
        "locked_c2b_receipt_sha256":A["HELPER_RECEIPT_SHA"],"source_weight_receipt_sha256":old_rec_sha,
        "input_pins":{A["PREFIX"]+k+".lean":h for k,h in pins.items()},"moment_mode":mode,
        "weight_source":old_selector+" immutable negative left-W weights; verbatim",
        "weight_slots":[6,2,6],"stored_weight_sign":-1,"outer_program_sign":1,"stock_column_sign":-1,
        "denominator":A["DEN"],"input_denominator_power":1,"clear_radical_factor":2,
        "widths":[19,6,28],"radix_exponent":B["RADIX_BITS"],"strict_bound_bits":bounds,
        "carry_slots":0,"caps":B["CAPS"],"observed":B["observed"],"lean_sha256":sha(data),
        "order_sha256":sha(order),
    }
    receipt_bytes = (json.dumps(receipt,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt_bytes)<=B["CAPS"]["output_total_bytes"],"total output cap")
    out.mkdir(exist_ok=False)
    for n,raw in ((leaf,data),("ORDER.sha256",order),("receipt.json",receipt_bytes)):
        with (out/n).open("xb") as f:
            f.write(raw)
    print(json.dumps({"selector":selector,"observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt_bytes)},sort_keys=True))


if __name__ == "__main__":
    main()
