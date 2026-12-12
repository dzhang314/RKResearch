#!/usr/bin/env python3
"""One fixed signed B cross radical limb 1, 1.c*2.a - 1.a*2.c.

Reuse the immutable A-tail parser, signed stencil convolution and
independent folded packed check. No A replay, no other B/C limb,
no dot or target input.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
TAIL = "ai-generated/research/sdirk8-w0-r0-cross-a-tail/"
TAIL_DRIVER = TAIL+"exact-w0-r0-cross-a-tail.py"
TAIL_SHA = "f321ce53a870bc60b69c47b08d3c3eb8bfab74e102dc04e2f8bc5514f1fc9adb"
TAIL_RECEIPT = TAIL+"one/receipt.json"
TAIL_RECEIPT_SHA = "4dd842349fdfe8dfa058b987daf952a79b2c1ee6837d7f47bc1938b1e066ef48"
TAIL_DATA_SHA = "93f5427aca881ba3eafbb2693e31e5191c9fb8f9187cdc15b028c15c256030f6"
PINS = {
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossAPilot":"a33dcb8c5ff9e3f91c559ca86de7854f84c0f7ae19b7710b761455bc3a8a15e0",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0TapeAssembly":"e0bea679a742c968113a314e4879cbe04648f7a7cf9917f4a74110a8e6b734e4",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry":"a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "IntegerPackedExprEquality":"6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "IntegerPolyPacking":"be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "IntegerPolyRootReplay":"d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1ClockData":"a42901ddeb506f63f22e463a7b655e2dcc4fecc3508f4c3427da9e09f23182ac",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2ClockData":"ce642245943ffc4e1f29fd13c86926435e08dc5e8f625de25f79eca95bebc52c",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1StrictData":"71226f6ed99ca9e44fcfedfdec23026efa4ec14b1071f7d0d120ba0daaae4ef0",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictData":"317038d682889560221a603745e08372e4bae348fc01376f66af4d8d60b7e19d",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossBCAssembly":"2f72c6685cbdc2228aa55c5d42b05f5b2202289fe17a233c3697e1e7fe1b8df2",
}
SIGNED_B_SOURCE = ("quadraticR0CrossLimbCheckbase"
                   "quadraticW0C1ClockTapequadraticW0C2StrictRemainder"
                   "quadraticW0C1StrictTapequadraticW0C2ClockRemainderremhighj")


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin_engine(path):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=65536,
         "bad canonical A-tail engine source")
    raw = path.read_bytes()
    need(len(raw)<=65536 and sha(raw)==TAIL_SHA,"immutable A-tail engine hash mismatch")
    return raw


def locked(repo):
    path = repo / TAIL_DRIVER
    raw = pin_engine(path)
    T = {"__name__":"_rk_w0_r0_cross_b_one_a_engine","__file__":str(path)}
    exec(compile(raw,str(path),"exec"),T)
    A,B=T["locked"](repo)
    rec=json.loads(A["pin"](repo / TAIL_RECEIPT,TAIL_RECEIPT_SHA))
    need(rec["selector"]=="cross-a-one" and rec["generator_sha256"]==TAIL_SHA and
         rec["lean_sha256"]==TAIL_DATA_SHA and rec["radical_limb"]==1 and
         rec["raw_radical_fold"]==[[1,1],[5,-1]] and rec["time_widths"]==[28,33,60,33,27] and
         rec["zero_driver_sha256"]==T["ENGINE_SHA"] and rec["zero_receipt_sha256"]==T["ENGINE_RECEIPT_SHA"],
         "immutable A-tail-one receipt ancestry mismatch")
    need(T["NS"]==A["NS"]==B["NS"]==NS and A["PREFIX"]==B["PREFIX"]==PREFIX and
         (A["RAW"],B["RAW"],B["N"],B["RADIX_BITS"])==(60,60,33,1024) and
         T["PACKED_RAW_FOLD"][1]==((1,1),(5,-1)) and
         T["SCALAR_TERMS"][1]==((0,1,1),(1,0,1),(2,3,-1),(3,2,-1)) and
         not any(B["observed"].values()),"immutable engine shape/stencil mismatch")
    return T,A,B


def plain(A,B,text,label,width):
    old = A["LEFT"]
    A["LEFT"]=width
    try:
        return A["short_tape"](B,text,label)
    finally:
        A["LEFT"]=old


def emit(B, rem, high):
    return f"""module

public import RKCert.ReviewedNative.{NS}W0R0CrossBCAssembly

@[expose] public section

/-! Data only: B cross, radical limb 1, with 33 retained slots
and 28 exact high slots. No equality asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R0CrossBOneBase : ℕ := {hex(B["BASE"])}

def quadraticW0R0CrossBOneRemainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R0CrossBOneCarry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--selector",required=True,action="append",choices=("cross-b-one",))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args=parser.parse_args()
    need(args.selector==["cross-b-one"],"one fixed B-one selector required")
    out=args.out
    need(args.repo.is_absolute() and args.repo.is_dir(),"canonical absolute repo required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and
         not os.path.lexists(out),"output must be absolute, isolated and absent")
    T,A,B=locked(args.repo)
    need(len(PINS)==11,"bad fixed input count")
    files={k:A["pin"](args.repo/(PREFIX+k+".lean"),h).decode("utf-8") for k,h in PINS.items()}
    fold=B["before"](files[NS+"TimeCarry"],
        "def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
        "def quadraticTapeCarryCheck")
    need(fold==T["FOLD_SOURCE"],"stock product fold text differs")
    signed=B["before"](files[NS+"W0R0CrossBCAssembly"],
        "def quadraticW0R0CrossBLimbCheck (j : Fin 4) (base : ℕ) (rem high : IntegerPolyRootReplay.ZP) : Bool :=",
        "def quadraticW0R0CrossCLimbCheck")
    need(signed==SIGNED_B_SOURCE,"stock B order/sign differs")

    A["RAW"]=B["RAW"]=61
    A["TERMS"]=T["SCALAR_TERMS"][1]
    B["CAPS"]={**B["CAPS"],"scalar_products":8000,"packed_bits":62464}
    a=plain(A,B,files[NS+"W0C1ClockData"],"Clock",28)
    b=B["paid_tape"](files[NS+"W0C2StrictData"],"C2Strict",174)
    c=plain(A,B,files[NS+"W0C1StrictData"],"Strict",29)
    d=B["paid_tape"](files[NS+"W0C2ClockData"],"C2Clock",175)
    for tape,twidth,nbits in ((a,28,260),(b,33,696),(c,29,260),(d,33,700)):
        need(len(tape)==4 and all(len(row)==twidth for row in tape),"selected tape dimensions")
        need(all(abs(y).bit_length()<=nbits for row in tape for y in row),"selected input bit cap")
    rem,high=A["primary"](B,a,b,c,d)
    need(len(rem)==33 and len(high)==28 and all(abs(y).bit_length()<=967 for y in rem+high),
         "fixed B-one coefficient width/bit cap")
    bound=T["packed_comparison"](B,1,a,b,c,d,rem,high)
    need(bound<=973,"fixed B-one source+target norm cap")
    need((B["observed"]["scalar_products"],B["observed"]["packed_products"],
          B["observed"]["exact_divisions"])==(7768,561,0),"wrong fixed operation counts")
    data=emit(B,rem,high)
    leaf=NS+"W0R0CrossBOneData.lean"
    order=f"{sha(data)}  {PREFIX}{leaf}\n".encode("ascii")
    rec={"selector":"cross-b-one","scope":"single signed B limb 1 candidate only",
         "generator_sha256":sha(Path(__file__).read_bytes()),"a_tail_driver_sha256":TAIL_SHA,
         "a_tail_limb_one_receipt_sha256":TAIL_RECEIPT_SHA,
         "zero_driver_sha256":T["ENGINE_SHA"],"zero_receipt_sha256":T["ENGINE_RECEIPT_SHA"],
         "helper_sha256":A["HELPER_SHA"],"helper_receipt_sha256":A["HELPER_RECEIPT_SHA"],
         "input_pins":{PREFIX+k+".lean":h for k,h in PINS.items()},
         "signed_expression":"c1.c*c2.a - c1.a*c2.c","radical_limb":1,
         "raw_radical_fold":[[1,1],[5,-1]],"time_widths":[28,33,29,33,61,33,28],
         "radix_exponent":1024,"coefficient_bound_bits":967,"strict_bound_bits":bound,
         "caps":B["CAPS"],"observed":B["observed"],"lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt=(json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt)<=B["CAPS"]["output_total_bytes"],"total output cap")
    out.mkdir(exist_ok=False)
    for n,blob in ((leaf,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/n).open("xb") as f:
            f.write(blob)
    print(json.dumps({"selector":"cross-b-one","observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__=="__main__":
    main()
