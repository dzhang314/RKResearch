#!/usr/bin/env python3
"""One separately gated remaining bare dot limb: 0, 2, or 3.

Reuse the immutable dot-one input parser and source links. No earlier
main, repeated limb one, other selected limb, target, or outside scale.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
PAID = "ai-generated/research/sdirk8-w0-r0-dot-one/"
ONE_DRIVER = PAID+"exact-w0-r0-dot-one.py"
ONE_DRIVER_SHA = "20b21ea7a7fcd4132dcebd25402eb22b2f9470dbf3e1e503ec09463f3e7abbaa"
ONE_RECEIPT = PAID+"receipt.json"
ONE_RECEIPT_SHA = "a060d0f175b6148a6d4d68452c49e3baaacda0af7031b3888f1c2bf439c0baa1"
ONE_DATA = NS+"W0R0DotOneData"
ONE_DATA_SHA = "3ff2a7d1b477ff9b0d54091d9bea7e87b95ef91b662cbadcea4feafd6047a32e"
ONE_CHECKED = NS+"W0R0DotOneChecked"
ONE_CHECKED_SHA = "be50ef7694753d4294e6eaf6434917fa4da30e13c062940f6614e168567f432d"
LEFT_BITS = ((761,760,764,763),(758,756,761,760),(760,758,763,761))
RIGHT_BITS = ((692,690,695,694),(696,694,699,697),(695,693,698,696))
WIDTH, RAW, RADIX_BITS = 33,65,1480
# selector -> limb, label, hard scalar count, exact scalar count,
# hard packed count, exact packed count, coefficient bits, combined norm bits.
SELECT = {
    "dot-zero": (0,"Zero",16500,16452,880,875,1468,1474),
    "dot-two": (2,"Two",23400,23298,890,884,1472,1478),
    "dot-three": (3,"Three",19900,19824,885,878,1470,1476),
}
FLAT = {
    0: ((0,0,1),(1,3,-1),(2,2,-1),(3,1,-1),(3,3,-10)),
    2: ((0,2,1),(1,1,1),(2,0,1),(1,3,10),(2,2,10),(3,1,10),(3,3,99)),
    3: ((0,3,1),(1,2,1),(2,1,1),(3,0,1),(2,3,10),(3,2,10)),
}
FOLDS = {0:((0,1),(4,-1),(6,-10)), 2:((2,1),(4,10),(6,99)), 3:((3,1),(5,10))}


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def locked(repo):
    path = repo / ONE_DRIVER
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= 65536,
         "bad paid dot-one source")
    raw = path.read_bytes()
    need(len(raw) <= 65536 and sha(raw) == ONE_DRIVER_SHA, "dot-one source pin differs")
    H = {"__name__":"_rk_w0_r0_dot_tail_locked_one", "__file__":str(path)}
    exec(compile(raw,str(path),"exec"),H)
    B,count = H["locked"](repo)
    prior = H["pin"](repo/ONE_RECEIPT,ONE_RECEIPT_SHA)
    rec = json.loads(prior)
    need(rec["selector"] == "dot-one" and rec["radical_limb"] == 1 and
         rec["generator_sha256"] == ONE_DRIVER_SHA and rec["lean_sha256"] == ONE_DATA_SHA and
         rec["signed_expression"] == "A*C3.a + B*C3.b + C*C3.c" and
         rec["radical_fold"] == [[1,1],[5,-1]] and rec["time_widths"] == [33,33,65,33,32] and
         rec["radix_exponent"] == 1680 and rec["helper_sha256"] == H["HELPER_SHA"] and
         rec["helper_receipt_sha256"] == H["HELPER_RECEIPT_SHA"] and
         rec["input_pins"] == {PREFIX+k+".lean":h for k,h in H["PINS"].items()} and
         rec["observed"] == {"scalar_products":13080,"packed_products":869,"exact_divisions":0,
                             "scalar_bits":1461,"packed_bits":108980},
         "checked dot-one receipt ancestry mismatch")
    need(H["NS"] == NS and H["PREFIX"] == PREFIX and len(H["PINS"]) == 26 and
         (B["N"],B["RAW"],B["RADIX_BITS"]) == (33,65,1680) and
         not any(B["observed"].values()), "immutable helper schema differs")
    return H,B,count+len(raw)+len(prior)


def validate_rows(tapes,exponents):
    need(len(tapes) == len(exponents) == 3, "bare dot arms")
    for bank,eb in zip(tapes,exponents):
        need(len(bank) == len(eb) == 4, "radical rows")
        for row,bits in zip(bank,eb):
            need(len(row) == WIDTH and all(abs(x).bit_length() <= bits for x in row),
                 "source-backed actual row coefficient bit cap")


def primary(B,i,left,right):
    mul,guard = B["mul"],B["guard"]
    out = [0]*RAW
    for p,q in zip(left,right):
        for j,k,w in FLAT[i]:
            src = p[j] if abs(w)==1 else [mul(w,x) for x in p[j]]
            for e,x in enumerate(src):
                for f,y in enumerate(q[k]):
                    v = mul(x,y)
                    out[e+f] = guard(out[e+f]+(-v if w==-1 else v))
    return out[:WIDTH],out[WIDTH:]


def independently_pack(B,i,left,right,rem,high,norm_bits):
    mul,total,guard,norm = (B[k] for k in ("mul","total","guard","norm"))
    lpack,rpack = ([[B["pack"](row) for row in bank] for bank in tapes] for tapes in (left,right))

    def raw(p,q,n):
        return total((mul(p[j],q[n-j],True) for j in range(4) if 0<=n-j<4),True)

    def fold(p,q):
        result = []
        for n,w in FOLDS[i]:
            v = raw(p,q,n)
            result.append(v if w==1 else -v if w==-1 else mul(w,v,True))
        return total(result,True)

    lhs = total((fold(p,q) for p,q in zip(lpack,rpack)),True)
    rhs = total((B["pack"](rem),B["packshift"](B["pack"](high),WIDTH)),True)
    need(guard(lhs-rhs,True)==0, "independent raw-grouped signed dot mismatch")

    ln,rn = ([[norm(row) for row in bank] for bank in tapes] for tapes in (left,right))
    def abs_product(a,b,w):
        v = mul(a,b)
        return v if abs(w)==1 else mul(abs(w),v)

    syntactic = total(abs_product(p[j],q[k],w) for p,q in zip(ln,rn) for j,k,w in FLAT[i])
    bound = total((syntactic,norm(rem),norm(high)))
    need(bound.bit_length() <= norm_bits and bound < B["BASE"], "selected dot source+split norm cap")
    return bound.bit_length()


def emit(B,label,i,rem,high):
    return f"""module

public import RKCert.ReviewedNative.{NS}W0R0DotAssembly

@[expose] public section

/-! Data only: radical limb {i} of the bare determinant dot,
with 33 retained and 32 exact high slots. No equality asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R0Dot{label}Base : ℕ := {hex(B["BASE"])}

def quadraticW0R0Dot{label}Remainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R0Dot{label}Carry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--selector",required=True,action="append",choices=tuple(SELECT))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(len(args.selector)==1, "one separately approved dot-tail selector is required")
    selector, = args.selector
    i,label,scalar_cap,scalar_count,packed_cap,packed_count,coefficient_bits,norm_bits = SELECT[selector]
    need(sorted(FLAT[i]) == sorted((a,n-a,w) for n,w in FOLDS[i]
         for a in range(4) if 0<=n-a<4), "flat/grouped selected stencil disagreement")
    out = args.out
    need(args.repo.is_absolute() and args.repo.is_dir(), "absolute canonical repo required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink()
         and not os.path.lexists(out), "absolute isolated absent output required")
    H,B,count = locked(args.repo)
    extra = {ONE_DATA:ONE_DATA_SHA, ONE_CHECKED:ONE_CHECKED_SHA}
    need(not (set(H["PINS"])&set(extra)), "duplicate fixed dot-tail input")
    pins = {**H["PINS"],**extra}
    need(len(pins)==28, "unexpected Lean input pin count")
    files = {}
    for k,h in pins.items():
        raw = H["pin"](args.repo/(PREFIX+k+".lean"),h)
        count += len(raw)
        need(count <= 524288, "aggregate input byte cap")
        if k not in extra:
            files[k] = raw.decode("utf-8")
    H["links"](B,files)
    B["CAPS"] = {**B["CAPS"],"scalar_products":scalar_cap,"packed_products":packed_cap,
                 "scalar_bits":1480,"packed_bits":96200}
    B["RADIX_BITS"],B["BASE"] = RADIX_BITS,1<<RADIX_BITS
    left,right = H["load_tapes"](B,files)
    validate_rows(left,LEFT_BITS)
    validate_rows(right,RIGHT_BITS)
    rem,high = primary(B,i,left,right)
    need(len(rem)==33 and len(high)==32 and
         all(abs(x).bit_length() <= coefficient_bits for x in rem+high), "selected split width or bit cap")
    bound = independently_pack(B,i,left,right,rem,high,norm_bits)
    need((B["observed"]["scalar_products"],B["observed"]["packed_products"],
          B["observed"]["exact_divisions"]) == (scalar_count,packed_count,0), "fixed operation counts differ")

    data = emit(B,label,i,rem,high)
    leaf = NS+"W0R0Dot"+label+"Data.lean"
    order = f"{sha(data)}  {PREFIX}{leaf}\n".encode("ascii")
    helpers = {ONE_DRIVER:ONE_DRIVER_SHA,ONE_RECEIPT:ONE_RECEIPT_SHA,
               H["HELPER"]:H["HELPER_SHA"],H["HELPER_RECEIPT"]:H["HELPER_RECEIPT_SHA"]}
    need(len(helpers)==4, "unexpected helper pin count")
    record = {"selector":selector,"scope":"one remaining bare determinant dot limb only",
              "generator_sha256":sha(Path(__file__).read_bytes()),"helper_pins":helpers,
              "input_pins":{PREFIX+k+".lean":h for k,h in pins.items()},"input_total_bytes":count,
              "left_bits":LEFT_BITS,"right_bits":RIGHT_BITS,"radical_limb":i,"radical_fold":FOLDS[i],
              "signed_expression":"A*C3.a + B*C3.b + C*C3.c","time_widths":[33,33,65,33,32],
              "radix_exponent":RADIX_BITS,"coefficient_bound_bits":coefficient_bits,
              "strict_bound_bits":bound,"caps":B["CAPS"],"observed":B["observed"],
              "lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt = (json.dumps(record,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt) <= B["CAPS"]["output_total_bytes"], "aggregate output cap")
    out.mkdir(exist_ok=False)
    for name,blob in ((leaf,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as f:
            f.write(blob)
    print(json.dumps({"selector":selector,"observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__ == "__main__":
    main()
