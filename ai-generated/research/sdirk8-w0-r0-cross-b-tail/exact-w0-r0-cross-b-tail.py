#!/usr/bin/env python3
"""One separately authorized remaining B-cross radical limb 0, 2 or 3.

Reuse immutable B-one and A library routines under non-main names.
Always read only c1.c*c2.a-c1.a*c2.c time inputs. No B-one rerun,
C, dot, target or previous main.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
BONE = "ai-generated/research/sdirk8-w0-r0-cross-b-one/"
BONE_DRIVER = BONE+"exact-w0-r0-cross-b-one.py"
BONE_SHA = "46d0b628d500de11f88a7ac4b1f7d0b57808c0eabd8b41db611d1f8350786927"
BONE_RECEIPT = BONE+"receipt.json"
BONE_RECEIPT_SHA = "6aecdde04c21a81dba791d218fa0df2eeffcade69ebdedaf88796c2a45d6fbaf"
BONE_DATA_SHA = "c6e5d2c2bfe02adcfe4f384e52b260796b4edcfbc948df6aea4bf475a006ca49"
BONE_CHECKED_SHA = "be08070094f416567d7ef7e13a321895710cf980f1644d2207f1f909fc93b22f"
B_ASSEMBLY_SHA = "b5d2fe09fb6a3bfcd8ca12fd071a0ce6a7f31f1f5c43d244c20c8a279471f512"
SELECT = {
    "cross-b-zero": (0,"Zero",10000,9710,565,969,975),
    "cross-b-two": (2,"Two",14000,13594,571,972,979),
    "cross-b-three": (3,"Three",12000,11652,567,970,976),
}
ZERO_TERMS = ((0,0,1),(1,3,-1),(2,2,-1),(3,1,-1),(3,3,-10))
TAIL_TERMS = {
    2: ((0,2,1),(1,1,1),(2,0,1),(1,3,10),(2,2,10),(3,1,10),(3,3,99)),
    3: ((0,3,1),(1,2,1),(2,1,1),(3,0,1),(2,3,10),(3,2,10)),
}
EXPECTED_FOLDS = {0:((0,1),(4,-1),(6,-10)),2:((2,1),(4,10),(6,99)),3:((3,1),(5,10))}


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def locked(repo):
    path=repo / BONE_DRIVER
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=65536,
         "bad immutable B-one source")
    raw=path.read_bytes()
    need(len(raw)<=65536 and sha(raw)==BONE_SHA,"immutable B-one source differs")
    Q={"__name__":"_rk_w0_r0_cross_b_tail_locked_one","__file__":str(path)}
    exec(compile(raw,str(path),"exec"),Q)
    T,A,B=Q["locked"](repo)
    prev=json.loads(A["pin"](repo / BONE_RECEIPT,BONE_RECEIPT_SHA))
    need(prev["selector"]=="cross-b-one" and prev["generator_sha256"]==BONE_SHA and
         prev["lean_sha256"]==BONE_DATA_SHA and prev["radical_limb"]==1 and
         prev["signed_expression"]=="c1.c*c2.a - c1.a*c2.c" and
         prev["time_widths"]==[28,33,29,33,61,33,28] and prev["radix_exponent"]==1024 and
         prev["a_tail_driver_sha256"]==Q["TAIL_SHA"] and
         prev["a_tail_limb_one_receipt_sha256"]==Q["TAIL_RECEIPT_SHA"] and
         prev["observed"]["scalar_products"]==7768 and prev["observed"]["packed_products"]==561,
         "checked B-one receipt ancestry mismatch")
    need(len(Q["PINS"])==11 and Q["NS"]==A["NS"]==NS and
         (A["RAW"],B["RAW"],B["N"],B["RADIX_BITS"])==(60,60,33,1024) and
         A["TERMS"]==ZERO_TERMS and all(T["SCALAR_TERMS"][j]==TAIL_TERMS[j] and
         T["PACKED_RAW_FOLD"][j]==EXPECTED_FOLDS[j] for j in (2,3)),
         "immutable lower engine or fold identities differ")
    return Q,T,A,B


def emit(B, label, i, rem, high):
    return f"""module

public import RKCert.ReviewedNative.{NS}W0R0CrossBAssembly

@[expose] public section

/-! Data only: signed B cross radical limb {i}, with width 33
and exact high tape width 28. No comparison asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R0CrossB{label}Base : ℕ := {hex(B["BASE"])}

def quadraticW0R0CrossB{label}Remainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R0CrossB{label}Carry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--selector",required=True,action="append",choices=tuple(SELECT))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args=parser.parse_args()
    need(len(args.selector)==1,"one separately approved B-tail selector is required")
    selector,=args.selector
    i,label,scalar_cap,scalar_count,pack_count,coefficient_bits,norm_bits=SELECT[selector]
    out=args.out
    need(args.repo.is_absolute() and args.repo.is_dir(),"canonical absolute repo required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and
         not os.path.lexists(out),"output must be absolute, isolated and absent")
    Q,T,A,B=locked(args.repo)
    extra={NS+"W0R0CrossBOneData":BONE_DATA_SHA,NS+"W0R0CrossBOneChecked":BONE_CHECKED_SHA,
           NS+"W0R0CrossBAssembly":B_ASSEMBLY_SHA}
    need(not (set(Q["PINS"]) & set(extra)),"duplicate fixed B-tail pin")
    pins={**Q["PINS"],**extra}
    need(len(pins)==14,"unexpected selected source pin count")
    files={k:A["pin"](args.repo/(Q["PREFIX"]+k+".lean"),h).decode("utf-8") for k,h in pins.items()}
    fold=B["before"](files[NS+"TimeCarry"],
        "def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
        "def quadraticTapeCarryCheck")
    need(fold==T["FOLD_SOURCE"],"stock quartic fold text mismatch")
    sign=B["before"](files[NS+"W0R0CrossBCAssembly"],
        "def quadraticW0R0CrossBLimbCheck (j : Fin 4) (base : ℕ) (rem high : IntegerPolyRootReplay.ZP) : Bool :=",
        "def quadraticW0R0CrossCLimbCheck")
    need(sign==Q["SIGNED_B_SOURCE"],"stock B sign or order mismatch")
    A["RAW"]=B["RAW"]=61
    A["TERMS"]=ZERO_TERMS if i==0 else TAIL_TERMS[i]
    B["CAPS"]={**B["CAPS"],"scalar_products":scalar_cap,"packed_bits":62464}
    a=Q["plain"](A,B,files[NS+"W0C1ClockData"],"Clock",28)
    b=B["paid_tape"](files[NS+"W0C2StrictData"],"C2Strict",174)
    c=Q["plain"](A,B,files[NS+"W0C1StrictData"],"Strict",29)
    d=B["paid_tape"](files[NS+"W0C2ClockData"],"C2Clock",175)
    for tape,width,bits in ((a,28,260),(b,33,696),(c,29,260),(d,33,700)):
        need(len(tape)==4 and all(len(row)==width for row in tape),"unexpected immutable input width")
        need(all(abs(y).bit_length()<=bits for row in tape for y in row),"immutable input bit cap")
    rem,high=A["primary"](B,a,b,c,d)
    need(len(rem)==33 and len(high)==28 and all(abs(y).bit_length()<=coefficient_bits for y in rem+high),
         "B-tail output width/bit cap")
    # Two independent raw-grouped checkers, using only the active B
    # inputs. The old A-zero function on these inputs is not a replay of A.
    if i==0:
        bound=A["independently_pack"](B,a,b,c,d,rem,high)
    else:
        bound=T["packed_comparison"](B,i,a,b,c,d,rem,high)
    need(bound<=norm_bits,"strict B-tail source+target norm cap")
    need((B["observed"]["scalar_products"],B["observed"]["packed_products"],
          B["observed"]["exact_divisions"])==(scalar_count,pack_count,0),"wrong fixed operation counts")
    data=emit(B,label,i,rem,high)
    leaf=NS+"W0R0CrossB"+label+"Data.lean"
    order=f"{sha(data)}  {Q['PREFIX']}{leaf}\n".encode("ascii")
    rec={"selector":selector,"scope":"one remaining signed B cross limb only",
         "generator_sha256":sha(Path(__file__).read_bytes()),"b_one_driver_sha256":BONE_SHA,
         "b_one_receipt_sha256":BONE_RECEIPT_SHA,"a_tail_driver_sha256":Q["TAIL_SHA"],
         "a_tail_one_receipt_sha256":Q["TAIL_RECEIPT_SHA"],"a_zero_driver_sha256":T["ENGINE_SHA"],
         "a_zero_receipt_sha256":T["ENGINE_RECEIPT_SHA"],"helper_sha256":A["HELPER_SHA"],
         "helper_receipt_sha256":A["HELPER_RECEIPT_SHA"],
         "input_pins":{Q["PREFIX"]+k+".lean":h for k,h in pins.items()},
         "signed_expression":"c1.c*c2.a - c1.a*c2.c","radical_limb":i,
         "raw_radical_fold":EXPECTED_FOLDS[i],"time_widths":[28,33,29,33,61,33,28],
         "radix_exponent":1024,"coefficient_bound_bits":coefficient_bits,
         "strict_bound_bits":bound,"caps":B["CAPS"],"observed":B["observed"],
         "lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt=(json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt)<=B["CAPS"]["output_total_bytes"],"total output cap")
    out.mkdir(exist_ok=False)
    for n,raw in ((leaf,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/n).open("xb") as f:
            f.write(raw)
    print(json.dumps({"selector":selector,"observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__=="__main__":
    main()
