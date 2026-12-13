#!/usr/bin/env python3
"""Exactly one stripped H dot Q tail limb, 0, 3, or 2.

Reuse the immutable j1 parser and R0 signed/packed methods, not their
entrypoints. No limb one, full dot, physical restore, r1, or Lean run.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
PAID = "ai-generated/research/sdirk8-w0-hq-stripped-one/"
ONE_DRIVER = PAID+"exact-w0-hq-stripped-one.py"
ONE_RECEIPT = PAID+"receipt.json"
ONE_ORDER = PAID+"ORDER.sha256"
ONE_DATA = PREFIX+NS+"W0R12HQDotOneData.lean"
ONE_CHECKED = PREFIX+NS+"W0R12HQDotOneChecked.lean"
TAIL_LEAN = PREFIX+NS+"W0R12HQDotTail.lean"
TAIL_METHODS = "ai-generated/research/sdirk8-w0-r0-dot-tail/exact-w0-r0-dot-tail.py"
EXTRA = {
    ONE_DRIVER: "ffa8793a16895da3f0b4229d4adba8a048eeaf86f68f7e7d1b99f795a410fd06",
    ONE_RECEIPT: "e16de1f646060c8db1b47d2b0d400d91cb2d0dedd7cfa7069cae1646f8b7a30c",
    ONE_ORDER: "52edf1a4090fc2f5b58f767339fa31d2dbbec0eba004e77cbb523e6ce46c2c10",
    ONE_DATA: "9cc07d6d2846a75faf17317e67a2616c0cf44f1a2c4941c69ca51bfb50aa6083",
    ONE_CHECKED: "ee093b535bb0f832fe16c280e1b4751ce8a2d29dc6ec51b7d6ea0f194e24ec45",
    TAIL_LEAN: "9dcd4f972e4be198ef33555ba777a604e10c4a183c1941aaba27a74a1e10a29e",
    TAIL_METHODS: "5270ff84b29f37b3b29243a7bf69677ef7d90aad9840107861752b1fae775f30",
}
WIDTH, RAW, HIGH, RADIX_BITS = 31, 61, 30, 1488
INPUT_FILE_CAP, INPUT_TOTAL_CAP, OUTPUT_TOTAL_CAP = 32768, 409600, 40960
H_BITS, Q_BITS = (760,756,756), (696,700,700)
SIGNED = "Hbar.a*Qbar.a + Hbar.b*Qbar.b + Hbar.c*Qbar.c"
# One selector: j, label, exact scalar and packed counts,
# per-coefficient, combined L1 and packed register bit caps.
SELECT = {
    "h-dot-q-stripped-zero": (0,"Zero",14526,823,1467,1473,90753),
    "h-dot-q-stripped-three": (3,"Three",17508,826,1468,1474,90754),
    "h-dot-q-stripped-two": (2,"Two",20586,832,1470,1476,90756),
}
# z^4=10z^2-1, z^5=10z^3-z, z^6=99z^2-10.
FOLDS = {0:((0,1),(4,-1),(6,-10)), 3:((3,1),(5,10)), 2:((2,1),(4,10),(6,99))}


def need(ok,why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path,expected):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=INPUT_FILE_CAP,
         f"bad fixed input {path}")
    raw = path.read_bytes()
    need(len(raw)<=INPUT_FILE_CAP and sha(raw)==expected,f"input hash mismatch {path}")
    return raw


def methods(repo,blobs,path,namespace):
    env = {"__name__":namespace,"__file__":str(repo/path)}
    exec(compile(blobs[path],str(repo/path),"exec"),env)
    return env


def locked(repo,i,caps,coeff_bits):
    blobs = {p:pin(repo/p,h) for p,h in EXTRA.items()}
    H = methods(repo,blobs,ONE_DRIVER,"_rk_hq_tail_paid_loader_only")
    need(H["NS"]==NS and H["PREFIX"]==PREFIX and
         (H["N"],H["RAW"],H["RADIX"])==(WIDTH,RAW,RADIX_BITS) and
         H["SEL"]=="h-dot-q-stripped-one","proved j1 loader schema mismatch")
    # The j1 loader reads only hash-pinned sources and their literal operands.
    A,B,h,q,count = H["locked"](repo)
    lean = {PREFIX+k+".lean":v for k,v in H["PINS"].items()}
    helpers = dict(H["HELPERS"])
    need(len(lean)==48 and len(helpers)==4 and not (set(lean)&set(helpers)) and
         not ((set(lean)|set(helpers))&set(EXTRA)),"duplicate or missing inherited pin")
    rec = json.loads(blobs[ONE_RECEIPT])
    need(rec["selector"]==H["SEL"] and rec["radical_limb"]==1 and
         rec["raw_radical_fold"]==[[1,1],[5,-1]] and rec["external_scale_products"]==0 and
         rec["generator_sha256"]==EXTRA[ONE_DRIVER] and rec["lean_sha256"]==EXTRA[ONE_DATA] and
         rec["order_sha256"]==EXTRA[ONE_ORDER] and
         blobs[ONE_ORDER]==f"{EXTRA[ONE_DATA]}  {ONE_DATA}\n".encode("ascii") and
         rec["input_pins"]==lean and rec["helper_pins"]==helpers and
         rec["input_total_bytes"]==count==344727 and rec["signed_expression"]==SIGNED and
         (rec["H_input_width"],rec["H_dropped_prefix"],rec["Q_input_width"],rec["Q_retained_prefix"])
         ==(32,1,33,31) and rec["H_limb_bits"]==list(H_BITS) and rec["Q_limb_bits"]==list(Q_BITS) and
         rec["split"]==[WIDTH,HIGH] and rec["radix_exponent"]==RADIX_BITS and
         rec["caps"]==H["CAPS"] and rec["strict_bound_bits"]==1434 and
         rec["observed"]=={"scalar_products":11544,"packed_products":817,"exact_divisions":0,
                           "scalar_bits":1434,"packed_bits":90713},
         "accepted j1 receipt ancestry mismatch")
    before = B["before"]
    need(before(blobs[TAIL_LEAN].decode("utf-8"),
                "def quadraticW0R12HQDotLimbCheck (j : Fin 4) (base : ℕ) (rem high : ZP) : Bool :=",
                "theorem quadratic_w0_r12_hq_dot_syntax_width")==
         "quadraticDotWidthLimbCheck31quadraticW0R12HQLeftquadraticW0R12HQRightjbaseremhigh",
         "selected symbolic carry does not use the paid H/Q prefix and width")
    need(before(blobs[ONE_CHECKED].decode("utf-8"),
                "theorem quadratic_w0_r12_hq_dot_one_checked :",
                "theorem quadratic_w0_r12_hq_dot_one_remainder_read")==
         "quadraticW0R12HQDotOneCheckquadraticW0R12HQDotOneBasequadraticW0R12HQDotOneRemainder"
         "quadraticW0R12HQDotOneCarry=true:=bydecide","wrong checked j1 source")
    need(A["FLAT"]==((0,1,1),(1,0,1),(2,3,-1),(3,2,-1)) and
         (A["WIDTH"],A["RAW"])==(WIDTH,RAW) and
         (B["RAW"],B["RADIX_BITS"],B["BASE"])==(RAW,RADIX_BITS,1<<RADIX_BITS) and
         B["observed"]=={"scalar_products":0,"packed_products":0,"exact_divisions":0,
                         "scalar_bits":0,"packed_bits":0} and
         len(h)==len(q)==3 and all(len(bank)==4 and all(len(row)==WIDTH for row in bank) for bank in h+q),
         "paid literal operand or method configuration mismatch")

    T = methods(repo,blobs,TAIL_METHODS,"_rk_hq_tail_signed_and_packed_methods_only")
    need(T["NS"]==NS and T["PREFIX"]==PREFIX and
         (T["WIDTH"],T["RAW"],T["RADIX_BITS"])==(33,65,1480) and T["FOLDS"][i]==FOLDS[i],
         "fixed signed and packed tail stencil differs")
    flat,fold = T["FLAT"][i],FOLDS[i]
    need(sorted(flat)==sorted((a,n-a,w) for n,w in fold
         for a in range(4) if 0<=n-a<4),"flat and grouped signed folds disagree")
    k = len(flat)
    nonunit_flat = sum(abs(w)!=1 for _,_,w in flat)
    nonunit_group = sum(abs(w)!=1 for _,w in fold)
    l1_weight = sum(abs(w) for _,_,w in flat)
    pair_bits = max(a+b for a,b in zip(H_BITS,Q_BITS))
    need(caps["scalar_products"]==3*(k*WIDTH*WIDTH+nonunit_flat*WIDTH+k+nonunit_flat) and
         caps["packed_products"]==24*WIDTH+RAW+3*(k+nonunit_group) and
         coeff_bits==pair_bits+(3*WIDTH*l1_weight).bit_length() and
         caps["scalar_bits"]==pair_bits+(6*WIDTH*WIDTH*l1_weight).bit_length() and
         caps["packed_bits"]==(RAW-1)*RADIX_BITS+caps["scalar_bits"],
         "fixed operation or bit ledger mismatch")
    T.update({"WIDTH":WIDTH,"RAW":RAW,"FOLDS":{i:fold},"FLAT":{i:flat}})
    B.update({"CAPS":dict(caps)})
    pins = {**lean,**helpers,**EXTRA}
    count += sum(len(raw) for raw in blobs.values())
    need(len(pins)==59 and count<=INPUT_TOTAL_CAP,"fixed input count or aggregate byte cap")
    return T,B,h,q,pins,count


def emit(B,label,i,rem,high):
    return f"""module

public import RKCert.ReviewedNative.{NS}W0R12HQDotTail

@[expose] public section

/-! Data only: stripped H dot Q radical limb {i}, 31 retained and 30 high.
No checked equality, physical restoration or r1 target asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R12HQDot{label}Base : ℕ := {hex(B["BASE"])}

def quadraticW0R12HQDot{label}Remainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R12HQDot{label}Carry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument("--selector",required=True,action="append",choices=tuple(SELECT))
    ap.add_argument("--repo",required=True,type=Path)
    ap.add_argument("--out",required=True,type=Path)
    args = ap.parse_args()
    need(len(args.selector)==1,"exactly one separately approved stripped H dot Q tail limb")
    selector, = args.selector
    i,label,sc,pk,cb,nb,pb = SELECT[selector]
    repo,out = args.repo,args.out
    need(repo.is_absolute() and repo.is_dir() and not repo.is_symlink(),"absolute canonical repo required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and
         not os.path.lexists(out) and repo.resolve() not in out.resolve().parents,
         "isolated absent output required")
    caps = {"input_file_bytes":INPUT_FILE_CAP,"input_total_bytes":INPUT_TOTAL_CAP,
            "output_total_bytes":OUTPUT_TOTAL_CAP,"scalar_products":sc,"packed_products":pk,
            "exact_divisions":0,"scalar_bits":nb,"packed_bits":pb}
    T,B,h,q,pins,count = locked(repo,i,caps,cb)
    rem,high = T["primary"](B,i,h,q)
    need((len(rem),len(high))==(WIDTH,HIGH) and all(abs(v).bit_length()<=cb for v in rem+high),
         "padded split or output coefficient cap")
    bound = T["independently_pack"](B,i,h,q,rem,high,nb)
    need(bound<=nb and tuple(B["observed"][k] for k in
         ("scalar_products","packed_products","exact_divisions"))==(sc,pk,0),
         "fixed comparison count or norm mismatch")

    data = emit(B,label,i,rem,high)
    leaf = NS+"W0R12HQDot"+label+"Data.lean"
    order = f"{sha(data)}  {PREFIX}{leaf}\n".encode("ascii")
    rec = {"selector":selector,"scope":"only one selected stripped H dot Q tail limb",
           "generator_sha256":sha(Path(__file__).read_bytes()),"input_pins":pins,
           "input_total_bytes":count,"previous_receipt_sha256":EXTRA[ONE_RECEIPT],
           "signed_expression":SIGNED,"H_input_width":32,"H_dropped_prefix":1,
           "Q_input_width":33,"Q_retained_prefix":WIDTH,"H_limb_bits":H_BITS,"Q_limb_bits":Q_BITS,
           "radical_limb":i,"raw_radical_fold":FOLDS[i],"split":[WIDTH,HIGH],
           "radix_exponent":RADIX_BITS,"output_coefficient_bit_cap":cb,"strict_bound_bits":bound,
           "caps":caps,"observed":B["observed"],"external_scale_products":0,
           "lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt = (json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt)<=OUTPUT_TOTAL_CAP,"output byte cap")
    out.mkdir(exist_ok=False)
    for name,blob in ((leaf,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as stream:
            stream.write(blob)
    print(json.dumps({"selector":selector,"observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__=="__main__":
    main()
