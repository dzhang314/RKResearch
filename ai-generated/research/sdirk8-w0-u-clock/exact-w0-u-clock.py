#!/usr/bin/env python3
"""One positive U clock-polar coordinate, separate from paid mass.

Reuse the exactly pinned mass driver as a non-main library. The only
numeric weights read are the positive immutable C2 clock weights.
No mass recomputation, U strict, H, determinant, or upper powers.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
MASS_ENGINE_SHA = "f0ea8895848708ea17a5f90813f8226e68dd47c6c82e34afa2a2bd793c5c4e10"
MASS_RECEIPT_SHA = "23c86738778ec65efd39415c3006546c28bb96bb8af539c654b17ad23f14ce02"
MASS_DATA_SHA = "00c4f5f18b36f0c6c31186833e89a22a3846f52d4756e610e29272cfc6274820"
MASS_PROOF_SHA = "2b0e3f34b2b80480c2b3db754d5347649357445d64dcda794166282da873ac5a"
CLOCK_DATA_SHA = "ce642245943ffc4e1f29fd13c86926435e08dc5e8f625de25f79eca95bebc52c"
CLOCK_WEIGHTS_SHA = "f41ef84f14829e045e3798e93db4035d36de11c6b1ec8d6c88c3c43ed916fff5"
CLOCK_BANK_SHA = "fb5cf0a0c4815218939dbcb8fa75e785064f436edd2a75daedcb411d0f3ee2a4"
REPLACE = (NS+"W0C2MassData",NS+"W0C2MassWeightsRead",NS+"R0MassPolarBank")
INPUT_EXTRA = {NS+"W0C2ClockData":CLOCK_DATA_SHA,NS+"W0C2ClockWeightsRead":CLOCK_WEIGHTS_SHA,
               NS+"R0ClockPolarBank":CLOCK_BANK_SHA,NS+"W0C0MassChecked":MASS_PROOF_SHA}


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path,h):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=65536,
         f"bad immutable source {path}")
    raw = path.read_bytes()
    need(len(raw)<=65536 and sha(raw)==h,f"immutable pin differs {path}")
    return raw


def locked(repo,engine,receipt):
    raw = pin(engine,MASS_ENGINE_SHA)
    prev = pin(receipt,MASS_RECEIPT_SHA)
    rec = json.loads(prev)
    M = {"__name__":"_rk_w0_u_clock_locked_mass","__file__":str(engine)}
    exec(compile(raw,str(engine),"exec"),M)
    need(M["NS"]==NS and M["PREFIX"]==PREFIX and
         (M["DEN"],M["W"],M["RAW"],M["RADIX_BITS"])==(449821627807829572516,19,28,384)
         and len(M["PINS"])==16 and rec["selector"]=="u-mass"
         and rec["generator_sha256"]==MASS_ENGINE_SHA and rec["lean_sha256"]==MASS_DATA_SHA
         and rec["widths"]==[19,6,28] and rec["carry_slots"]==0
         and rec["input_pins"]=={PREFIX+k+".lean":h for k,h in M["PINS"].items()}
         and rec["helper_pins"]=={M["A_ENGINE"]:M["A_SHA"],M["B_ENGINE"]:M["B_SHA"],
                                  M["B_RECEIPT"]:M["B_RECEIPT_SHA"]}
         and rec["observed"]=={"scalar_products":6363,"packed_products":434,"exact_divisions":72,
                               "scalar_bits":259,"packed_bits":10623}, "mass engine or lineage differs")
    A,B,n = M["locked"](repo)
    need(not any(B["observed"].values()),"earlier arithmetic ran")
    return M,A,B,n+len(raw)+len(prev)


def emit(B,tape):
    rows = B["fmt_vec"](B["fmt_list"](r) for r in tape)
    return f"""module

public import RKCert.ReviewedNative.{NS}W0C0JProjection

@[expose] public section

/-! Data only: positive clock coordinate of U, four exact
28-slot tapes. The checked C2 clock weights are not copied. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0C0ClockBase : ℕ := {hex(B["BASE"])}

def quadraticW0C0ClockTape : QuadraticTimeTapes :=
  {rows}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--selector",required=True,action="append",choices=("u-clock",))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--mass-engine",required=True,type=Path)
    parser.add_argument("--mass-receipt",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(args.selector==["u-clock"],"one fixed positive U clock selector required")
    out = args.out
    need(args.repo.is_absolute() and args.repo.is_dir() and args.mass_engine.is_absolute()
         and args.mass_receipt.is_absolute(),"absolute selected inputs required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink()
         and not os.path.lexists(out),"absolute isolated absent output required")
    M,A,B,count = locked(args.repo,args.mass_engine,args.mass_receipt)
    need(set(REPLACE)<=M["PINS"].keys() and not INPUT_EXTRA.keys()&M["PINS"].keys(),
         "clock pin specialization mismatch")
    pins = {**{k:h for k,h in M["PINS"].items() if k not in REPLACE},**INPUT_EXTRA}
    need(len(pins)==17,"wrong exact clock Lean pin count")
    files = {}
    for k,h in pins.items():
        data = pin(args.repo/(PREFIX+k+".lean"),h)
        count += len(data)
        need(count<=M["CAPS"]["input_total_bytes"],"aggregate input byte cap")
        if k!=NS+"W0C0MassChecked":
            files[k] = data.decode("utf-8")
    M["links"](B,files)
    clock = B["before"](files[NS+"R0ClockPolarBank"],"def quadraticR0ClockMatrix : Kernels R :=",
                         "theorem quadratic_r0_clock_word_basis")
    need(clock=="funij=>((i.val+1:ℕ):R)*(mass(i.val+j.val+2):R)",
         "stock clock weight uses wrong row index")
    weights = A["paid_weights"](B,files[NS+"W0C2ClockData"],"C2Clock",6)
    p1 = B["original_tape"](files[NS+"JetLiteral"],files[NS+"W0TapeInput"])
    need(len(p1)==4 and all(len(x)==19 for x in p1),"wrong exact original P1 width")
    tape = A["primary"](B,p1,weights)
    need(len(tape)==4 and all(len(x)==28 for x in tape),"non-exact plain clock width")
    bounds = A["exact_compare"](B,p1,weights,tape)
    need((B["observed"]["scalar_products"],B["observed"]["packed_products"],
          B["observed"]["exact_divisions"])==(6363,434,72),"fixed clock operation count differs")

    data = emit(B,tape)
    leaf = NS+"W0C0ClockData.lean"
    order = f"{sha(data)}  {PREFIX}{leaf}\n".encode("ascii")
    record = {"selector":"u-clock","scope":"one positive U.c plain coordinate only",
              "generator_sha256":sha(Path(__file__).read_bytes()),
              "mass_engine_sha256":MASS_ENGINE_SHA,"mass_receipt_sha256":MASS_RECEIPT_SHA,
              "helper_pins":{M["A_ENGINE"]:M["A_SHA"],M["B_ENGINE"]:M["B_SHA"],
                             M["B_RECEIPT"]:M["B_RECEIPT_SHA"]},
              "input_pins":{PREFIX+k+".lean":h for k,h in pins.items()},
              "input_total_bytes":count,"weight_source":"positive paid C2 clock weights verbatim",
              "outer_program_sign":1,"stock_column_sign":1,"normalization":"2*D*normalized column 0 .c",
              "denominator":M["DEN"],"input_denominator_power":1,"clear_radical_factor":2,
              "widths":[19,6,28],"radix_exponent":M["RADIX_BITS"],"strict_bound_bits":bounds,
              "carry_slots":0,"caps":M["CAPS"],"observed":B["observed"],
              "lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt = (json.dumps(record,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt)<=M["CAPS"]["output_total_bytes"],"aggregate output cap")
    out.mkdir(exist_ok=False)
    for name,blob in ((leaf,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as dst:
            dst.write(blob)
    print(json.dumps({"selector":"u-clock","observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__=="__main__":
    main()
