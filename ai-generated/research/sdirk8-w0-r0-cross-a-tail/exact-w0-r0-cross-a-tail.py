#!/usr/bin/env python3
"""Fixed separately selected A-only radical limb 1, 2 or 3.

Reuse the checked zero engine's input parser and scalar convolution under
a non-main name. Independently group the selected raw packed radical
degrees. Limb zero, the other cross components, the dot and the target
are not evaluated.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
ZERO = "ai-generated/research/sdirk8-w0-r0-cross-a-zero/"
ENGINE = ZERO+"exact-w0-r0-cross-a-zero.py"
ENGINE_SHA = "defb9b51a6cef1b4a1a047c5609d5b4f660c054f189134313e63e4746f72d98c"
ENGINE_RECEIPT = ZERO+"receipt.json"
ENGINE_RECEIPT_SHA = "d1de6b35b9db5e38c5a7b70f0d524e728cd77d87071d97037f426e92ac576504"
ZERO_DATA_SHA = "18c04964ae61c06882046adabcd436389f862568f1dc69b39a9da4d5cc94bf8d"
ZERO_CHECKED_SHA = "e1ea4a6dd8649d9b60b804bcbd03397c742e0bfa0e2515657885a0a711371cc7"
ASSEMBLY_SHA = "14c810b7a1c9fd24fc9d97706c250f7d7c85a6230aa89872fd5c4ebc39534112"
SELECT = {
    "cross-a-one": (1,"One",8000,7632,556,972,978),
    "cross-a-two": (2,"Two",14000,13356,566,977,983),
    "cross-a-three": (3,"Three",12000,11448,562,975,981),
}
SCALAR_TERMS = {
    1: ((0,1,1),(1,0,1),(2,3,-1),(3,2,-1)),
    2: ((0,2,1),(1,1,1),(2,0,1),(1,3,10),(2,2,10),(3,1,10),(3,3,99)),
    3: ((0,3,1),(1,2,1),(2,1,1),(3,0,1),(2,3,10),(3,2,10)),
}
PACKED_RAW_FOLD = {
    1: ((1,1),(5,-1)),
    2: ((2,1),(4,10),(6,99)),
    3: ((3,1),(5,10)),
}
FOLD_SOURCE = ("letc:=quadraticRawTapeProductpq"
               "![.minus(.minus(c0)(c4))(.coeff10(c6)),.minus(c1)(c5),"
               ".plus(.plus(c2)(.coeff10(c4)))(.coeff99(c6)),.plus(c3)(.coeff10(c5))]")


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def locked(repo):
    path = repo / ENGINE
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=65536,
         "bad checked zero engine source")
    raw = path.read_bytes()
    need(len(raw)<=65536 and sha(raw)==ENGINE_SHA,"checked zero engine hash mismatch")
    A = {"__name__":"_rk_w0_r0_cross_a_locked_zero","__file__":str(path)}
    exec(compile(raw,str(path),"exec"),A)
    prev = json.loads(A["pin"](repo / ENGINE_RECEIPT,ENGINE_RECEIPT_SHA))
    need(prev["selector"]=="cross-a-zero" and prev["generator_sha256"]==ENGINE_SHA and
         prev["lean_sha256"]==ZERO_DATA_SHA and prev["radical_limb"]==0 and
         prev["time_widths"]==[28,33,60,33,27] and prev["radix_exponent"]==1024 and
         prev["signed_expression"]=="c1.b*c2.c - c1.c*c2.b" and prev["caps"]==A["CAPS"],
         "signed zero ancestry mismatch")
    B = A["helpers"](repo)
    need(A["NS"]==NS and len(A["PINS"])==10 and
         (A["LEFT"],A["N"],A["RAW"],A["RADIX_BITS"])==(28,33,60,1024) and
         (B["N"],B["RAW"],B["RADIX_BITS"],B["CAPS"])==(33,60,1024,A["CAPS"]) and
         not any(B["observed"].values()),"unexpected checked zero engine shape")
    return A,B


def packed_comparison(B, i, a, b, c, d, rem, high):
    mul,total,guard,norm = (B[k] for k in ("mul","total","guard","norm"))
    u,v,w,x = [[B["pack"](limb) for limb in q] for q in (a,b,c,d)]

    def raw(p,q,n):
        return total((mul(p[j],q[n-j],True) for j in range(4) if 0<=n-j<4),True)

    def fold(p,q):
        result = []
        for degree,weight in PACKED_RAW_FOLD[i]:
            value = raw(p,q,degree)
            result.append(value if weight==1 else -value if weight==-1 else mul(weight,value,True))
        return total(result,True)

    lhs = guard(fold(u,v)-fold(w,x),True)
    rhs = total((B["pack"](rem), B["packshift"](B["pack"](high),33)),True)
    need(lhs==rhs,"independent signed tail-limb carry mismatch")
    na,nb,nc,nd = [[norm(limb) for limb in q] for q in (a,b,c,d)]
    def syntax_norm(p,q):
        return total(mul(abs(k),mul(p[j],q[l])) for j,l,k in SCALAR_TERMS[i])
    bound = total((syntax_norm(na,nb),syntax_norm(nc,nd),norm(rem),norm(high)))
    need(bound<B["BASE"],"signed expression source+target norm exceeds radix")
    return bound.bit_length()


def emit(B, label, limb, rem, high):
    return f"""module

public import RKCert.ReviewedNative.{NS}W0R0CrossAAssembly

@[expose] public section

/-! Data only: the signed A cross radical limb {limb}, with its
33-slot remainder and 27-slot high tape. No equality asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R0CrossA{label}Base : ℕ := {hex(B["BASE"])}

def quadraticW0R0CrossA{label}Remainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R0CrossA{label}Carry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--selector", required=True, action="append", choices=tuple(SELECT))
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    need(len(args.selector)==1,"one separately approved A-tail selector is required")
    selector, = args.selector
    i,label,scalar_cap,scalar_count,pack_count,coefficient_bits,norm_bits = SELECT[selector]
    out = args.out
    need(args.repo.is_absolute() and args.repo.is_dir(),"canonical absolute repo required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and
         not os.path.lexists(out),"output must be absolute, isolated and absent")
    A,B=locked(args.repo)
    extra={NS+"W0R0CrossAZeroData":ZERO_DATA_SHA,
           NS+"W0R0CrossAZeroChecked":ZERO_CHECKED_SHA,NS+"W0R0CrossAAssembly":ASSEMBLY_SHA}
    need(not (set(A["PINS"]) & set(extra)),"duplicate selected input pin")
    pins={**A["PINS"],**extra}
    need(len(pins)==13,"unexpected exact input count")
    files={k:A["pin"](args.repo/(A["PREFIX"]+k+".lean"),h).decode("utf-8") for k,h in pins.items()}
    fold=B["before"](files[NS+"TimeCarry"],
        "def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
        "def quadraticTapeCarryCheck")
    need(fold==FOLD_SOURCE,"literal TimeCarry fold changed")

    # Override only the new isolated dictionary; no old main or
    # zero arithmetic is called, and no old helper file changes.
    A["TERMS"]=SCALAR_TERMS[i]
    B["CAPS"]={**B["CAPS"],"scalar_products":scalar_cap}
    a=A["short_tape"](B,files[NS+"W0C1MassData"],"Mass")
    b=B["paid_tape"](files[NS+"W0C2ClockData"],"C2Clock",175)
    c=A["short_tape"](B,files[NS+"W0C1ClockData"],"Clock")
    d=B["paid_tape"](files[NS+"W0C2MassData"],"C2Mass",175)
    need(all(len(q)==4 for q in (a,b,c,d)),"unexpected radical width")
    need(all(abs(y).bit_length()<=264 for q in (a,c) for r in q for y in r),"left bit cap")
    need(all(abs(y).bit_length()<=700 for q in (b,d) for r in q for y in r),"right bit cap")
    rem,high=A["primary"](B,a,b,c,d)
    need(len(rem)==33 and len(high)==27,"bad split width")
    need(all(abs(y).bit_length()<=coefficient_bits for y in rem+high),"limb coefficient bound")
    bound=packed_comparison(B,i,a,b,c,d,rem,high)
    need(bound<=norm_bits,"limb source+target norm cap")
    need((B["observed"]["scalar_products"],B["observed"]["packed_products"],
          B["observed"]["exact_divisions"])==(scalar_count,pack_count,0),"wrong fixed operation counts")

    data=emit(B,label,i,rem,high)
    leaf=NS+"W0R0CrossA"+label+"Data.lean"
    order=f"{sha(data)}  {A['PREFIX']}{leaf}\n".encode("ascii")
    rec={"selector":selector,"scope":"one remaining A cross limb only; no evaluation of limb zero",
         "generator_sha256":sha(Path(__file__).read_bytes()),"zero_driver_sha256":ENGINE_SHA,
         "zero_receipt_sha256":ENGINE_RECEIPT_SHA,
         "input_pins":{A["PREFIX"]+k+".lean":h for k,h in pins.items()},
         "signed_expression":"c1.b*c2.c - c1.c*c2.b","radical_limb":i,
         "raw_radical_fold":PACKED_RAW_FOLD[i],"time_widths":[28,33,60,33,27],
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


if __name__ == "__main__":
    main()
