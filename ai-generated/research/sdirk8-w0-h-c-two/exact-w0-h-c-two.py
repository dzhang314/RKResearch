#!/usr/bin/env python3
"""Fixed H.c radical limb 2: U.a*R.b - U.b*R.a.

Reuse the checked limb-1 shape and tape loader only. No old main,
old limb arithmetic, other H.c limb, H.c, dot or target.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
INGRESS = NS+"W0R12HCCrossOne"
LEAF = NS+"W0R12HCCrossTwoData.lean"
OLD = "ai-generated/research/sdirk8-w0-h-c-one/"
LOADER = OLD+"exact-w0-h-c-one.py"
LOADER_SHA = "5b6464fc34cb7159fbda23b4287949132ae2c85650e31a426ff575a3620e9984"
ONE_RECEIPT = OLD+"receipt.json"
ONE_RECEIPT_SHA = "541a757e4e3f507ada8fb61264404aee68faf2913fc94978780645a86c16980a"
ONE_ORDER = OLD+"ORDER.sha256"
ONE_ORDER_SHA = "1e122743748d5be1a101f8fd4b6c3d8ce373f14c7d50041b75d56eb8ee5927c6"
ONE_DATA = PREFIX+NS+"W0R12HCCrossOneData.lean"
ONE_DATA_SHA = "656167d600e54112ca1289d7647bd165fc0a2dff07e7ffd64827e7bc463437c2"
ONE_CHECKED = PREFIX+NS+"W0R12HCCrossOneChecked.lean"
ONE_CHECKED_SHA = "3a3027749ebd52aed4573eb5ac4d8b0c09f1418820a65c7f1803db13db303a4d"
ZERO_DATA = PREFIX+NS+"W0R12HCCrossZeroData.lean"
ZERO_DATA_SHA = "b030f057c8e98c1465d46b1b28339f73731e42dba84534b945862c2b8f14f98c"
ZERO_CHECKED = PREFIX+NS+"W0R12HCCrossZeroChecked.lean"
ZERO_CHECKED_SHA = "b36bf406ed090ce68dc047cba44a3921b4d66581e52d4b1f2e8ef9b49ff59cf4"
EXTRA = {ZERO_DATA:ZERO_DATA_SHA,ZERO_CHECKED:ZERO_CHECKED_SHA,LOADER:LOADER_SHA,ONE_RECEIPT:ONE_RECEIPT_SHA,ONE_ORDER:ONE_ORDER_SHA,
         ONE_DATA:ONE_DATA_SHA,ONE_CHECKED:ONE_CHECKED_SHA}
N, RAW, RADIX_BITS = 32, 60, 1024
CAPS = {"input_file_bytes":32768,"input_total_bytes":196608,"output_total_bytes":24576,
        "scalar_products":13018,"packed_products":562,"exact_divisions":0,
        "scalar_bits":1013,"packed_bits":61440}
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
    need(prev["selector"]=="h-c-one" and prev["radical_limb"]==1 and
         prev["signed_expression"]=="U.a*R.b - U.b*R.a" and
         prev["time_widths"]==[29,32,28,32,60,32,28] and prev["raw_radical_fold"]==[[1,1],[5,-1]] and
         (prev["generator_sha256"],prev["lean_sha256"],prev["order_sha256"])==
         (LOADER_SHA,ONE_DATA_SHA,ONE_ORDER_SHA) and
         extra[ONE_ORDER]==f"{ONE_DATA_SHA}  {ONE_DATA}\n".encode("ascii"),
         "wrong previously checked H.c input")
    Q = {"__name__":"_rk_w0_h_c_zero_one_loader_only","__file__":str(repo/LOADER)}
    exec(compile(extra[LOADER],str(repo/LOADER),"exec"),Q)
    need((Q["NS"],Q["PREFIX"],Q["N"],Q["RAW"],Q["RADIX_BITS"])==
         (NS,PREFIX,N,RAW,RADIX_BITS),"wrong locked H.c tape loader")
    # The earlier loader checks widths and hashes and does not
    # evaluate either H.c arithmetic path.
    B,tapes,was_bytes = Q["reuse"](repo)
    pins = {PREFIX+k+".lean":h for k,h in Q["PINS"].items()}
    need(prev["input_pins"]==pins and prev["helper_pins"]==Q["HELPERS"]
         and was_bytes==prev["input_total_bytes"] and not any(B["observed"].values()),
         "earlier loader identity or fresh counters")
    all_pins = {**pins,**Q["HELPERS"],**EXTRA}
    bytes_in = was_bytes+sum(len(x) for x in extra.values())
    need(len(all_pins)==28 and bytes_in<=CAPS["input_total_bytes"],"aggregate pin/byte cap")

    # The fixed loader verifies the complete stock quartic fold,
    # the signed operands, and the time prefix before returning.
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
    need(all(abs(x).bit_length()<=1007 for x in raw),"H.c limb-2 coefficient cap")
    rem,high = raw[:N],raw[N:]
    need((len(rem),len(high))==(32,28),"fixed 32+28 split")
    return rem,high


def packed_reference(B,a,b,c,d,rem,high):
    mul,total,guard,norm,pack = (B[k] for k in ("mul","total","guard","norm","pack"))
    pa,pb,pc,pd = [[pack(row) for row in p] for p in (a,b,c,d)]

    def part(p,q):
        # Raw degrees two, four and six; z^4 and z^6 contribute
        # 10z^2 and 99z^2, respectively.
        r2 = total((mul(p[i],q[2-i],True) for i in (0,1,2)),True)
        r4 = total((mul(p[i],q[4-i],True) for i in (1,2,3)),True)
        r6 = mul(p[3],q[3],True)
        return total((r2,mul(10,r4,True),mul(99,r6,True)),True)

    lhs = guard(part(pa,pb)-part(pc,pd),True)
    rhs = total((pack(rem),B["packshift"](pack(high),N)),True)
    need(lhs==rhs,"independent packed H.c limb-2 mismatch")
    na,nb,nc,nd = [[norm(row) for row in p] for p in (a,b,c,d)]

    def syntax_terms(p,q):
        for i,j,w in TERMS:
            u = mul(p[i],q[j])
            yield u if abs(w)==1 else mul(abs(w),u)

    bound = total((total(syntax_terms(na,nb)),total(syntax_terms(nc,nd)),norm(rem),norm(high)))
    need(bound<B["BASE"] and bound.bit_length()<=1013,"combined signed syntax norm/radix cap")
    return bound.bit_length()


def emit(B,rem,high):
    return f"""module

public import RKCert.ReviewedNative.{INGRESS}

@[expose] public section

/-! Data only: H.c radical limb 2, exact 32 retained and 28 high
time coefficients. No equality asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R12HCTwoBase : ℕ := {hex(B["BASE"])}

def quadraticW0R12HCTwoRemainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R12HCTwoCarry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--selector",required=True,action="append",choices=("h-c-two",))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(args.selector==["h-c-two"],"one fixed H.c two selector")
    need(args.repo.is_absolute() and args.repo.is_dir() and not args.repo.is_symlink(),
         "absolute canonical repo required")
    out = args.out
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink()
         and not os.path.lexists(out),"isolated absent output required")
    B,tapes,pins,bytes_in = reuse(args.repo)
    rem,high = signed_coeffs(B,*tapes)
    bound = packed_reference(B,*tapes,rem,high)
    need(tuple(B["observed"][k] for k in ("scalar_products","packed_products","exact_divisions"))==
         (13018,562,0),"fixed H.c limb-2 operation counts")

    data = emit(B,rem,high)
    order = f"{sha(data)}  {PREFIX}{LEAF}\n".encode("ascii")
    rec = {"selector":"h-c-two","scope":"H.c radical limb 2 only, no Lean, other cross, dot or target",
           "generator_sha256":sha(Path(__file__).read_bytes()),"input_pins":pins,
           "input_total_bytes":bytes_in,"prior_stock_check_shas":[ZERO_CHECKED_SHA,ONE_CHECKED_SHA],
           "signed_expression":"U.a*R.b - U.b*R.a","radical_limb":2,
           "raw_radical_fold":[[2,1],[4,10],[6,99]],"radix_exponent":RADIX_BITS,
           "time_widths":[29,32,28,32,60,32,28],"input_coefficient_bits":[258,735,259,735],
           "output_coefficient_bit_cap":1007,"strict_bound_bits":bound,
           "U_scale":"2*D","R_scale":"2*D^6","external_scale_multiplies":0,
           "caps":CAPS,"observed":B["observed"],"lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt = (json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt)<=CAPS["output_total_bytes"],"output cap")
    out.mkdir(exist_ok=False)
    for name,raw in ((LEAF,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as stream:
            stream.write(raw)
    print(json.dumps({"selector":"h-c-two","observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__ == "__main__":
    main()
