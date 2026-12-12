#!/usr/bin/env python3
"""Fixed c1.b*c2.c-c1.c*c2.b, radical limb zero only.

Read four already paid integer inputs. Compute one exact width-60
signed candidate via short convolution and independently check it
at a large radix from the three needed unreduced radical degrees.
No other limb, dot product, target scale, or previous main.
"""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
OLD = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/"
HELPER = OLD+"exact-w0-c2b.py"
HELPER_SHA = "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9"
HELPER_RECEIPT = OLD+"receipt.json"
HELPER_RECEIPT_SHA = "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4"
PINS = {
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1MassData":"6dbd58bb3a3b7f929bb7c0efb492046709d70d58f6f7dedc3b878a52ece41e77",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1ClockData":"a42901ddeb506f63f22e463a7b655e2dcc4fecc3508f4c3427da9e09f23182ac",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2MassData":"730661df540649a68f2cdd5cb0242086b5128de5caed107fe984f945a89ef8d2",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2ClockData":"ce642245943ffc4e1f29fd13c86926435e08dc5e8f625de25f79eca95bebc52c",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0TapeAssembly":"e0bea679a742c968113a314e4879cbe04648f7a7cf9917f4a74110a8e6b734e4",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry":"a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "IntegerPackedExprEquality":"6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "IntegerPolyPacking":"be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "IntegerPolyRootReplay":"d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossAPilot":"a33dcb8c5ff9e3f91c559ca86de7854f84c0f7ae19b7710b761455bc3a8a15e0",
}
LEFT, N, RAW, RADIX_BITS = 28,33,60,1024
TERMS = ((0,0,1),(1,3,-1),(2,2,-1),(3,1,-1),(3,3,-10))
CAPS = {"input_file_bytes":65536,"output_total_bytes":32768,
        "scalar_products":10000,"packed_products":600,"exact_divisions":0,
        "scalar_bits":992,"packed_bits":61440}


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path, h):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=CAPS["input_file_bytes"],
         f"bad input {path}")
    raw = path.read_bytes()
    need(len(raw)<=CAPS["input_file_bytes"] and sha(raw)==h,f"input hash mismatch {path}")
    return raw


def helpers(repo):
    path = repo / HELPER
    raw = pin(path,HELPER_SHA)
    old = json.loads(pin(repo / HELPER_RECEIPT,HELPER_RECEIPT_SHA))
    need(old["generator_sha256"]==HELPER_SHA and old["selector"]=="W0 doubled signed c2.b only",
         "signed helper ancestry mismatch")
    B = {"__name__":"_rk_w0_r0_cross_a_zero_helpers","__file__":str(path)}
    exec(compile(raw,str(path),"exec"),B)
    need((B["NS"],B["PREFIX"],B["N"])==(NS,PREFIX,N) and not any(B["observed"].values()),
         "unexpected helper schema")
    B.update({"CAPS":dict(CAPS),"RAW":RAW,"RADIX_BITS":RADIX_BITS,"BASE":1<<RADIX_BITS})
    return B


def short_tape(B, text, label):
    start = f"def quadraticW0C1{label}Tape : QuadraticTimeTapes :="
    stop = "\nend RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace"
    rows = B["rows_of"](B["before"](text,start,stop),"",4)
    out = []
    for row in rows:
        bits = row.split(",")
        need(len(bits)==LEFT and all(re.fullmatch(r"-?0x[0-9a-f]{1,66}",x) for x in bits),
             "bad plain left tape width")
        out.append([int(x,16) for x in bits])
    return out


def primary(B, a, b, c, d):
    mul,guard = B["mul"],B["guard"]
    out = [0]*RAW
    for sign,left,right in ((1,a,b),(-1,c,d)):
        for i,j,k in TERMS:
            scaled = [mul(sign*k,x) for x in left[i]]
            for e,x in enumerate(scaled):
                for f,y in enumerate(right[j]):
                    out[e+f] = guard(out[e+f]+mul(x,y))
    return out[:N],out[N:]


def independently_pack(B, a, b, c, d, rem, high):
    mul,total,guard,norm = (B[k] for k in ("mul","total","guard","norm"))
    u,v,w,x = [[B["pack"](limb) for limb in q] for q in (a,b,c,d)]

    def raw(p,q,n):
        return total((mul(p[i],q[n-i],True) for i in range(4) if 0<=n-i<4),True)

    def limb0(p,q):
        # Unreduced degrees 0, 4, 6; only 4 and 6 feed the constant
        # coefficient after z^4=10*z^2-1 and z^6=99*z^2-10.
        return total((raw(p,q,0),-raw(p,q,4),-mul(10,raw(p,q,6),True)),True)

    lhs = guard(limb0(u,v)-limb0(w,x),True)
    rhs = total((B["pack"](rem),B["packshift"](B["pack"](high),N)),True)
    need(lhs==rhs,"independent signed limb-zero carry mismatch")

    na,nb,nc,nd = [[norm(limb) for limb in q] for q in (a,b,c,d)]
    def syntactic_bound(p,q):
        return total(mul(abs(k),mul(p[i],q[j])) for i,j,k in TERMS)

    bound = total((syntactic_bound(na,nb),syntactic_bound(nc,nd),norm(rem),norm(high)))
    need(bound<B["BASE"],"actual outer expression plus remainder/carry norm exceeds radix")
    return bound.bit_length()


def emit(B, rem, high):
    return f"""module

public import RKCert.ReviewedNative.{NS}W0R0CrossAPilot

@[expose] public section

/-! Data only: one signed cross limb with a 33-slot remainder
and explicit 27-slot high carry. No comparison asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R0CrossAZeroBase : ℕ := {hex(B["BASE"])}

def quadraticW0R0CrossAZeroRemainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R0CrossAZeroCarry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--selector",required=True,action="append",choices=("cross-a-zero",))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(args.selector==["cross-a-zero"],"exactly one fixed pilot selector required")
    out = args.out
    need(args.repo.is_absolute() and args.repo.is_dir(),"canonical absolute repo required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and
         not os.path.lexists(out),"output must be absolute, isolated and absent")
    B = helpers(args.repo)
    files={k:pin(args.repo/(PREFIX+k+".lean"),h).decode("utf-8") for k,h in PINS.items()}
    a = short_tape(B,files[NS+"W0C1MassData"],"Mass")
    b = B["paid_tape"](files[NS+"W0C2ClockData"],"C2Clock",175)
    c = short_tape(B,files[NS+"W0C1ClockData"],"Clock")
    d = B["paid_tape"](files[NS+"W0C2MassData"],"C2Mass",175)
    need(all(len(q)==4 for q in (a,b,c,d)),"unexpected radical width")
    need(all(abs(y).bit_length()<=264 for q in (a,c) for r in q for y in r),"left bit cap")
    need(all(abs(y).bit_length()<=700 for q in (b,d) for r in q for y in r),"right bit cap")
    rem,high=primary(B,a,b,c,d)
    need(len(rem)==N and len(high)==27,"bad split width")
    need(all(abs(x).bit_length()<=974 for x in rem+high),"cross limb coefficient bound")
    bound = independently_pack(B,a,b,c,d,rem,high)
    need(bound<=980,"cross limb proof norm cap")
    need((B["observed"]["scalar_products"],B["observed"]["packed_products"],
          B["observed"]["exact_divisions"])==(9540,560,0),"unexpected fixed operation counts")
    data=emit(B,rem,high)
    leaf=NS+"W0R0CrossAZeroData.lean"
    order=f"{sha(data)}  {PREFIX}{leaf}\n".encode("ascii")
    rec={"selector":"cross-a-zero","scope":"one signed cross limb only; no Lean, dot or target",
         "generator_sha256":sha(Path(__file__).read_bytes()),"helper_sha256":HELPER_SHA,
         "helper_receipt_sha256":HELPER_RECEIPT_SHA,
         "input_pins":{PREFIX+k+".lean":h for k,h in PINS.items()},
         "signed_expression":"c1.b*c2.c - c1.c*c2.b","radical_limb":0,
         "raw_radical_degrees":[0,4,6],"radical_folds":{"4":-1,"6":-10},
         "time_widths":[28,33,60,33,27],"caps":CAPS,"radix_exponent":RADIX_BITS,
         "observed":B["observed"],"strict_bound_bits":bound,"lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt=(json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt)<=CAPS["output_total_bytes"],"output byte cap")
    out.mkdir(exist_ok=False)
    for n,raw in ((leaf,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/n).open("xb") as f:
            f.write(raw)
    print(json.dumps({"selector":"cross-a-zero","observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__ == "__main__":
    main()
