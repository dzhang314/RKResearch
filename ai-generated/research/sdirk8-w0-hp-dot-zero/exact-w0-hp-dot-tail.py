#!/usr/bin/env python3
"""Exactly one separately gated H dot P tail limb, in order 0, 3, 2.

Only the chosen limb is computed. Reuse the accepted H-dot-P limb-one
input loader and the reviewed bare-dot tail algorithms, not their main
entrypoints. No limb one, H dot Q, residual, outer scale, or Lean run.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
PAID = "ai-generated/research/sdirk8-w0-hp-dot-one/"
ONE_DRIVER = PAID+"exact-w0-hp-dot-one.py"
ONE_RECEIPT = PAID+"receipt.json"
ONE_ORDER = PAID+"ORDER.sha256"
ONE_DATA = PREFIX+NS+"W0R12HPDotOneData.lean"
ONE_CHECKED = PREFIX+NS+"W0R12HPDotOneChecked.lean"
TAIL_METHODS = "ai-generated/research/sdirk8-w0-r0-dot-tail/exact-w0-r0-dot-tail.py"
EXTRA = {
    ONE_DRIVER: "e211974930224cae6344d19e3be616e8ee55747631dac3bfca552c52b9fefd2a",
    ONE_RECEIPT: "37a8158caeb518af53de899154d93d413d37fc3124065d32943e4089ac016686",
    ONE_ORDER: "42293f9a67586e0b19d79ba97e8a172ca0c717c6b77531df90b978240866c330",
    ONE_DATA: "2b8301a30ae7361e004ee7e426cce498927ad0af1fd2f6995db3bb76ff7ff47e",
    ONE_CHECKED: "516183bd251500b0a07770744dd4dfdf9bee5b240fcb1898f9197f8ff3a76db7",
    TAIL_METHODS: "5270ff84b29f37b3b29243a7bf69677ef7d90aad9840107861752b1fae775f30",
}
WIDTH, RAW, RADIX_BITS = 32, 60, 1280
INPUT_FILE_CAP, INPUT_TOTAL_CAP, OUTPUT_TOTAL_CAP = 32768, 344064, 36864
SIGNED = "H.a*P.a + H.b*P.b + H.c*P.c"
# One selector -> radical limb, label, scalar products, packed products,
# per-coefficient bits, combined L1 bits, maximum packed register bits.
SELECT = {
    "h-dot-p-zero": (0,"Zero",13714,802,1223,1229,76749),
    "h-dot-p-three": (3,"Three",16536,808,1223,1229,76749),
    "h-dot-p-two": (2,"Two",19457,811,1226,1232,76752),
}
# Stock TimeCarry: z^4=10*z^2-1, z^5=10*z^3-z, z^6=99*z^2-10.
FOLDS = {0:((0,1),(4,-1),(6,-10)), 3:((3,1),(5,10)), 2:((2,1),(4,10),(6,99))}


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path, expected):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=INPUT_FILE_CAP,
         f"bad immutable input {path}")
    raw = path.read_bytes()
    need(len(raw)<=INPUT_FILE_CAP and sha(raw)==expected, f"input pin mismatch {path}")
    return raw


def methods(repo,blobs,path,namespace):
    env = {"__name__":namespace,"__file__":str(repo/path)}
    exec(compile(blobs[path],str(repo/path),"exec"),env)
    return env


def locked(repo,i,caps):
    blobs = {p:pin(repo/p,h) for p,h in EXTRA.items()}
    # This is the paid loader only: hashing, source anchors, signed literal
    # parsing. Its main with the j1 algorithms is never invoked.
    H = methods(repo,blobs,ONE_DRIVER,"_rk_hp_tail_locked_inputs_only")
    need(H["NS"]==NS and H["PREFIX"]==PREFIX and
         (H["N"],H["RAW"],H["RADIX_BITS"])==(WIDTH,RAW,RADIX_BITS),
         "paid H/P loader schema mismatch")
    A,B,h,p,count = H["locked"](repo)
    pins = {PREFIX+k+".lean":v for k,v in H["PINS"].items()}
    helpers = dict(H["HELPERS"])
    need(len(pins)==47 and len(helpers)==4 and not (set(pins)|set(helpers))&set(EXTRA),
         "unexpected or duplicate base input pin")
    need(A["FLAT"]==((0,1,1),(1,0,1),(2,3,-1),(3,2,-1)) and not any(B["observed"].values()),
         "paid tape provenance or counters mismatch")
    rec = json.loads(blobs[ONE_RECEIPT])
    need(rec["selector"]=="h-dot-p-one" and rec["radical_limb"]==1 and
         rec["generator_sha256"]==EXTRA[ONE_DRIVER] and rec["lean_sha256"]==EXTRA[ONE_DATA] and
         rec["order_sha256"]==EXTRA[ONE_ORDER] and
         blobs[ONE_ORDER]==f"{EXTRA[ONE_DATA]}  {ONE_DATA}\n".encode("ascii") and
         rec["input_pins"]==pins and rec["helper_pins"]==helpers and rec["input_total_bytes"]==count and
         rec["signed_expression"]==SIGNED and rec["raw_radical_fold"]==[[1,1],[5,-1]] and
         rec["left_widths"]==[32,32,32] and rec["right_widths"]==[29,28,28] and
         rec["split"]==[32,28] and rec["radix_exponent"]==1280 and
         rec["observed"]=={"scalar_products":10892,"packed_products":796,"exact_divisions":0,
                           "scalar_bits":1018,"packed_bits":76535},
         "accepted j1 receipt ancestry mismatch")
    need(len(h)==len(p)==3 and all(len(bank)==4 for bank in h+p) and
         all(len(row)==32 for bank in h for row in bank) and
         all(len(row)==w for bank,w in zip(p,(29,28,28)) for row in bank),
         "exact paid row widths differ")

    T = methods(repo,blobs,TAIL_METHODS,"_rk_hp_tail_signed_and_packed_methods_only")
    need(T["NS"]==NS and T["PREFIX"]==PREFIX and T["FOLDS"][i]==FOLDS[i],
         "grouped radical stencil differs from stock")
    flat = T["FLAT"][i]
    need(sorted(flat)==sorted((a,n-a,w) for n,w in FOLDS[i]
                               for a in range(4) if 0<=n-a<4),
         "independent flat and grouped stencils differ")
    T.update({"WIDTH":WIDTH,"RAW":RAW,"FOLDS":{i:FOLDS[i]},"FLAT":{i:flat}})
    B.update({"CAPS":dict(caps),"RADIX_BITS":RADIX_BITS,"BASE":1<<RADIX_BITS})
    combined = {**pins,**helpers,**EXTRA}
    count += sum(len(raw) for raw in blobs.values())
    need(len(combined)==57 and count<=INPUT_TOTAL_CAP, "aggregate input cap")
    return T,B,h,p,combined,count


def emit(B,label,i,rem,high):
    return f"""module

public import RKCert.ReviewedNative.{NS}W0R12HPDotOne

@[expose] public section

/-! Data only: the H dot P radical limb {i}, 32 retained and
28 high slots. No comparison or physical residual asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R12HPDot{label}Base : ℕ := {hex(B["BASE"])}

def quadraticW0R12HPDot{label}Remainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R12HPDot{label}Carry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--selector",required=True,action="append",choices=tuple(SELECT))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(len(args.selector)==1, "exactly one separately approved H dot P tail selector required")
    selector, = args.selector
    i,label,sc,pk,coeff_bits,norm_bits,packed_bits = SELECT[selector]
    repo,out = args.repo,args.out
    need(repo.is_absolute() and repo.is_dir() and not repo.is_symlink(),
         "absolute canonical repo required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink()
         and not os.path.lexists(out),"isolated absent output required")
    caps = {"input_file_bytes":INPUT_FILE_CAP,"input_total_bytes":INPUT_TOTAL_CAP,
            "output_total_bytes":OUTPUT_TOTAL_CAP,"scalar_products":sc,"packed_products":pk,
            "exact_divisions":0,"scalar_bits":norm_bits,"packed_bits":packed_bits}
    T,B,h,p,pins,count = locked(repo,i,caps)

    rem,high = T["primary"](B,i,h,p)
    need((len(rem),len(high))==(32,28) and
         all(abs(v).bit_length()<=coeff_bits for v in rem+high),"padded split or output coefficient cap")
    bound = T["independently_pack"](B,i,h,p,rem,high,norm_bits)
    need(bound<=norm_bits and B["observed"]["exact_divisions"]==0 and
         (B["observed"]["scalar_products"],B["observed"]["packed_products"])==(sc,pk),
         "fixed one-selector comparison/count mismatch")

    data = emit(B,label,i,rem,high)
    leaf = NS+"W0R12HPDot"+label+"Data.lean"
    order = f"{sha(data)}  {PREFIX}{leaf}\n".encode("ascii")
    record = {"selector":selector,"scope":"one selected H dot P radical limb only",
              "generator_sha256":sha(Path(__file__).read_bytes()),"input_pins":pins,
              "input_total_bytes":count,"signed_expression":SIGNED,"radical_limb":i,
              "raw_radical_fold":FOLDS[i],"radix_exponent":RADIX_BITS,"external_scale_products":0,
              "left_widths":[32,32,32],"right_widths":[29,28,28],"split":[32,28],
              "H_input_coefficient_bits":[950,949,950],"P_input_coefficient_bits":[262,263,262],
              "output_coefficient_bit_cap":coeff_bits,"strict_bound_bits":bound,
              "caps":caps,"observed":B["observed"],"lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt = (json.dumps(record,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt)<=OUTPUT_TOTAL_CAP,"output byte cap")
    out.mkdir(exist_ok=False)
    for name,raw in ((leaf,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as stream:
            stream.write(raw)
    print(json.dumps({"selector":selector,"observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__=="__main__":
    main()
