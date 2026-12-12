#!/usr/bin/env python3
"""Fixed H.b radical limb 2: U.c*R.a - U.a*R.c.

Reuse the checked limb-1 shape and tape loader only. No old main,
old limb arithmetic, other H.b limb, H.c, dot or target.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
SUPPORT = NS+"W0R12HBCrossSupport"
SUPPORT_PATH = PREFIX+SUPPORT+".lean"
SUPPORT_SHA = "6d8ec8d912413d62ae90394aee4ae72efa96748a50ef071fcf5a0e4864038b46"
LEAF = NS+"W0R12HBCrossTwoData.lean"
OLD = "ai-generated/research/sdirk8-w0-h-b-one/"
LOADER = OLD+"exact-w0-h-b-one.py"
LOADER_SHA = "30d61daf049456b6cea4bda2e72af6ab2606956c02cc620e26915bc29cfbd3ea"
ONE_RECEIPT = OLD+"receipt.json"
ONE_RECEIPT_SHA = "f1be504ccadf79b7c96c1edd07bde446e15a441e0cd60fb240631a0a1680e741"
ONE_ORDER = OLD+"ORDER.sha256"
ONE_ORDER_SHA = "702b503dfaa785c52cf55fe14f9100a2fc65779d0f208ce3b1b3c8d974504c7a"
ONE_DATA = PREFIX+NS+"W0R12HBCrossOneData.lean"
ONE_DATA_SHA = "4df7c60a8bf78970241f8dccd57f00a5f7b462431ff5ec998ff285afd60b47ee"
ONE_CHECKED = PREFIX+NS+"W0R12HBCrossOneChecked.lean"
ONE_CHECKED_SHA = "1e9481e49253409eac67b29b62ba21e07c266003b17bc91b9ad78a2db0cca05c"
ZERO_DATA = PREFIX+NS+"W0R12HBCrossZeroData.lean"
ZERO_DATA_SHA = "cbbee8bda7354307272f9d2968f3da491577f4c03cd3a5283662905807089c74"
ZERO_CHECKED = PREFIX+NS+"W0R12HBCrossZeroChecked.lean"
ZERO_CHECKED_SHA = "8c4c5d9537f64c844e41d606a2088e4c29125eb5ed2444ef00c46eb9e58876bd"
EXTRA = {ZERO_DATA:ZERO_DATA_SHA,ZERO_CHECKED:ZERO_CHECKED_SHA,LOADER:LOADER_SHA,ONE_RECEIPT:ONE_RECEIPT_SHA,ONE_ORDER:ONE_ORDER_SHA,
         ONE_DATA:ONE_DATA_SHA,ONE_CHECKED:ONE_CHECKED_SHA,SUPPORT_PATH:SUPPORT_SHA}
N, RAW, RADIX_BITS = 32, 60, 1024
CAPS = {"input_file_bytes":32768,"input_total_bytes":196608,"output_total_bytes":24576,
        "scalar_products":13018,"packed_products":562,"exact_divisions":0,
        "scalar_bits":1012,"packed_bits":61440}
TERMS = ((0,2,1),(1,1,1),(2,0,1),(1,3,10),(2,2,10),(3,1,10),(3,3,99))


def need(ok, message):
    if not ok:
        raise SystemExit(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path,digest):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=CAPS["input_file_bytes"],
         f"bad fixed input {path}")
    raw = path.read_bytes()
    need(len(raw)<=CAPS["input_file_bytes"] and sha(raw)==digest, f"pin mismatch {path}")
    return raw


def reuse(repo):
    extra = {k:pin(repo/k,h) for k,h in EXTRA.items()}
    prev = json.loads(extra[ONE_RECEIPT])
    need(prev["selector"]=="h-b-one" and prev["radical_limb"]==1 and
         prev["signed_expression"]=="U.c*R.a - U.a*R.c" and
         prev["time_widths"]==[28,32,29,32,60,32,28] and prev["raw_radical_fold"]==[[1,1],[5,-1]] and
         (prev["generator_sha256"],prev["lean_sha256"],prev["order_sha256"])==
         (LOADER_SHA,ONE_DATA_SHA,ONE_ORDER_SHA) and
         extra[ONE_ORDER]==f"{ONE_DATA_SHA}  {ONE_DATA}\n".encode("ascii"),
         "wrong previously checked H.b input")
    Q = {"__name__":"_rk_w0_h_b_zero_one_loader_only","__file__":str(repo/LOADER)}
    exec(compile(extra[LOADER],str(repo/LOADER),"exec"),Q)
    need((Q["NS"],Q["PREFIX"],Q["N"],Q["RAW"],Q["RADIX_BITS"])==
         (NS,PREFIX,N,RAW,RADIX_BITS),"wrong locked H.b tape loader")
    # The earlier loader checks widths and hashes and does not
    # evaluate either H.b arithmetic path.
    B,tapes,was_bytes = Q["reuse"](repo)
    pins = {PREFIX+k+".lean":h for k,h in Q["PINS"].items()}
    need(prev["input_pins"]==pins and prev["helper_pins"]==Q["HELPERS"]
         and was_bytes==prev["input_total_bytes"] and not any(B["observed"].values()),
         "earlier loader identity or fresh counters")
    all_pins = {**pins,**Q["HELPERS"],**EXTRA}
    bytes_in = was_bytes+sum(len(x) for x in extra.values())
    need(len(all_pins)==29 and bytes_in<=CAPS["input_total_bytes"],"aggregate pin/byte cap")
    h = extra[SUPPORT_PATH].decode("utf-8")
    before = B["before"]
    need(before(h,"def quadraticW0R12HBExpr (j : Fin 4) : IntegerPolyRootReplay.Packing.Expr :=",
                "def quadraticW0R12HBLimbCheck")=="quadraticR0CrossExpr"+Q["ARMS"]+"j" and
         before(h,"def quadraticW0R12HBLimbCheck (j : Fin 4) (base : ℕ) (rem high : ZP) : Bool :=",
                "theorem quadratic_w0_r12_h_b_check_one_eq")==
         "quadraticCrossWidthLimbCheck32base"+Q["ARMS"]+"remhighj", "generic H.b width/sign changed")
    B["CAPS"] = dict(CAPS)
    return B,tapes,all_pins,bytes_in


def signed_coeffs(B,a,b,c,d):
    mul,guard = B["mul"],B["guard"]
    raw = [0]*RAW
    for outer,p,q in ((1,a,b),(-1,c,d)):
        for i,j,w in TERMS:
            k = abs(w)
            left = p[i] if k==1 else [mul(k,u) for u in p[i]]
            sign = (outer>0)==(w>0)
            for e,x in enumerate(left):
                for f,y in enumerate(q[j]):
                    xy = mul(x,y)
                    raw[e+f] = guard(raw[e+f]+(xy if sign else -xy))
    need(all(abs(x).bit_length()<=1006 for x in raw),"H.b limb-2 coefficient cap")
    rem,high = raw[:N],raw[N:]
    need((len(rem),len(high))==(32,28),"fixed 32+28 split")
    return rem,high


def packed_reference(B,a,b,c,d,rem,high):
    mul,total,guard,norm,pack = (B[k] for k in ("mul","total","guard","norm","pack"))
    pa,pb,pc,pd = [[pack(row) for row in p] for p in (a,b,c,d)]

    def part(p,q):
        # Independently gather raw degrees 2,4,6: z^4 and z^6
        # contribute 10z^2 and 99z^2, respectively.
        r2 = total((mul(p[i],q[2-i],True) for i in (0,1,2)),True)
        r4 = total((mul(p[i],q[4-i],True) for i in (1,2,3)),True)
        r6 = mul(p[3],q[3],True)
        return total((r2,mul(10,r4,True),mul(99,r6,True)),True)

    lhs = guard(part(pa,pb)-part(pc,pd),True)
    rhs = total((pack(rem),B["packshift"](pack(high),N)),True)
    need(lhs==rhs,"independent packed H.b limb-2 mismatch")
    na,nb,nc,nd = [[norm(row) for row in p] for p in (a,b,c,d)]

    def syntax_terms(p,q):
        for i,j,w in TERMS:
            u = mul(p[i],q[j])
            yield u if abs(w)==1 else mul(abs(w),u)

    bound = total((total(syntax_terms(na,nb)),total(syntax_terms(nc,nd)),norm(rem),norm(high)))
    need(bound<B["BASE"] and bound.bit_length()<=1012,"combined signed syntax norm/radix cap")
    return bound.bit_length()


def emit(B,rem,high):
    return f"""module

public import RKCert.ReviewedNative.{SUPPORT}

@[expose] public section

/-! Data only: H.b radical limb 2, exact 32 retained and 28 high
time coefficients. No equality asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R12HBTwoBase : ℕ := {hex(B["BASE"])}

def quadraticW0R12HBTwoRemainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R12HBTwoCarry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--selector",required=True,action="append",choices=("h-b-two",))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(args.selector==["h-b-two"],"one fixed H.b two selector")
    need(args.repo.is_absolute() and args.repo.is_dir() and not args.repo.is_symlink(),
         "absolute canonical repo required")
    out = args.out
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink()
         and not os.path.lexists(out),"isolated absent output required")
    B,tapes,pins,bytes_in = reuse(args.repo)
    rem,high = signed_coeffs(B,*tapes)
    bound = packed_reference(B,*tapes,rem,high)
    need(tuple(B["observed"][k] for k in ("scalar_products","packed_products","exact_divisions"))==
         (13018,562,0),"fixed H.b limb-2 operation counts")

    data = emit(B,rem,high)
    order = f"{sha(data)}  {PREFIX}{LEAF}\n".encode("ascii")
    rec = {"selector":"h-b-two","scope":"H.b radical limb 2 only, no Lean, other cross, dot or target",
           "generator_sha256":sha(Path(__file__).read_bytes()),"input_pins":pins,
           "input_total_bytes":bytes_in,"prior_stock_check_shas":[ZERO_CHECKED_SHA,ONE_CHECKED_SHA],
           "signed_expression":"U.c*R.a - U.a*R.c","radical_limb":2,
           "raw_radical_fold":[[2,1],[4,10],[6,99]],"radix_exponent":RADIX_BITS,
           "time_widths":[28,32,29,32,60,32,28],"input_coefficient_bits":[258,735,258,734],
           "output_coefficient_bit_cap":1006,"strict_bound_bits":bound,
           "U_scale":"2*D","R_scale":"2*D^6","external_scale_multiplies":0,
           "caps":CAPS,"observed":B["observed"],"lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt = (json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt)<=CAPS["output_total_bytes"],"output cap")
    out.mkdir(exist_ok=False)
    for name,raw in ((LEAF,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as stream:
            stream.write(raw)
    print(json.dumps({"selector":"h-b-two","observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__ == "__main__":
    main()
