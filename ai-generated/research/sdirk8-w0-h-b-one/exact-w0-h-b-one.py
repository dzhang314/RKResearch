#!/usr/bin/env python3
"""Fixed first H.b radical limb, U.c*R.a - U.a*R.c.

Use just the four paid coordinate tapes, clipped in time only on R.
Replay one limb mod X^32 from one 59-slot arm and one 60-slot arm, both
kept in the same padded length 60. No older main or H.c arithmetic.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
INGRESS = NS+"W0R12HBCrossOne"
LEAF = INGRESS+"Data.lean"
H = "ai-generated/research/sdirk8-w0-h-a-one/"
H_SOURCE = H+"exact-w0-h-a-one.py"
H_SHA = "591980841dd16964009d4c4740de63d6de0dbd2a021d5c4a1e3d396e20c13235"
H_RECEIPT = H+"receipt.json"
H_RECEIPT_SHA = "5734ef7cc34e3a4463ddcc043345cf6c1f39a1b58a118f2e8825c3f9d9cfbdbf"
P = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/"
P_SOURCE = P+"exact-w0-c2b.py"
P_SHA = "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9"
P_RECEIPT = P+"receipt.json"
P_RECEIPT_SHA = "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4"
HELPERS = {H_SOURCE:H_SHA, H_RECEIPT:H_RECEIPT_SHA, P_SOURCE:P_SHA, P_RECEIPT:P_RECEIPT_SHA}
PINS = {
    NS+"W0R12HBCrossOne": "9a53c8f82a50507d3c639ae9bbc78425916935faa927d2174cbbb51302d71ea6",
    NS+"W0R12HCrossOne": "dc43fb2222ea8d476545eab6d012089a078f4a4864e67b4b7028a015ad72bb63",
    NS+"W0R12HACrossActual": "15979c8be276e8f488d09921f71bb73836cb37a4889be067c0a3ce78aacfdd50",
    NS+"TimeCarry": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    NS+"W0R0CrossAPilot": "a33dcb8c5ff9e3f91c559ca86de7854f84c0f7ae19b7710b761455bc3a8a15e0",
    NS+"W0C1Support": "81bf417011436e25a871240a3234c534c35eabb94003559d8bc79de90b56b87c",
    NS+"W0C0ClockData": "8091ea6f7e0d2601af97333c02351e22184669e23039984965d8745690dc9615",
    NS+"W0C0ClockChecked": "23389a2bfaa3c081ffbb439064fecb29c56ba34a3721ac2c8d37b86d024152d1",
    NS+"W0C0StrictData": "1d762c2c30a95617de2441a6ee67b29d144f8b18bd50ead3a68f0dbf1e215cd9",
    NS+"W0C0StrictChecked": "fbd190cd977bf05e556d040189ffd64df55d3dfe52c8debd52eee0a281a43e73",
    NS+"W0C3StrictData": "45858a108c53bba9cd0b6e2e7718cdd5b201477c499df6493372dfdd921f6621",
    NS+"W0C3StrictChecked": "2bd4219c7c3f756aa7bdfc25d88d25d7e1eb23895a067901eb7b5d8da6a79f9c",
    NS+"W0C3ClockData": "200142355c7d781995a7493d79b4f2ed3241bad24ddfcae3b3bc5cba3ed0f5a9",
    NS+"W0C3ClockChecked": "793f7bac529df82e6ae0c1184180d5533865a24b0e53f24b269202c0156cbeab",
    "IntegerPackedExprEquality": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "IntegerPolyPacking": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "IntegerPolyRootReplay": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
}
N, RAW, RADIX_BITS = 32, 60, 1024
CAPS = {"input_file_bytes":32768,"input_total_bytes":196608,"output_total_bytes":24576,
        "scalar_products":7304,"packed_products":552,"exact_divisions":0,
        "scalar_bits":1007,"packed_bits":61440}
ARMS = ("quadraticW0C0ClockTape(quadraticTapePrefix32quadraticW0C3StrictRemainder)"
        "quadraticW0C0StrictTape(quadraticTapePrefix32quadraticW0C3ClockRemainder)")
TERMS = ((0,1,1),(1,0,1),(2,3,-1),(3,2,-1))


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path,digest):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=CAPS["input_file_bytes"],
         f"bad fixed input {path}")
    raw = path.read_bytes()
    need(len(raw)<=CAPS["input_file_bytes"] and sha(raw)==digest, f"pin mismatch {path}")
    return raw


def reuse(repo):
    pinned = {k:pin(repo/(PREFIX+k+".lean"),h) for k,h in PINS.items()}
    helper = {k:pin(repo/k,h) for k,h in HELPERS.items()}
    bytes_in = sum(len(x) for x in pinned.values())+sum(len(x) for x in helper.values())
    need(len(pinned)==17 and len(helper)==4 and bytes_in<=CAPS["input_total_bytes"],
         "fixed byte ingress cap")
    hp, bp = json.loads(helper[H_RECEIPT]), json.loads(helper[P_RECEIPT])
    need(hp["generator_sha256"]==H_SHA and hp["selector"]=="h-a-one" and
         hp["helper_pins"]=={P_SOURCE:P_SHA,P_RECEIPT:P_RECEIPT_SHA} and
         bp["generator_sha256"]==P_SHA and bp["selector"]=="W0 doubled signed c2.b only",
         "wrong parser or packing helper ancestry")
    J = {"__name__":"_rk_w0_h_b_one_parse_only","__file__":str(repo/H_SOURCE)}
    B = {"__name__":"_rk_w0_h_b_one_pack_only","__file__":str(repo/P_SOURCE)}
    exec(compile(helper[H_SOURCE],str(repo/H_SOURCE),"exec"),J)
    exec(compile(helper[P_SOURCE],str(repo/P_SOURCE),"exec"),B)
    need(J["NS"]==B["NS"]==NS and J["PREFIX"]==B["PREFIX"]==PREFIX and
         (J["N"],J["RAW"],J["RADIX_BITS"])==(32,59,1024) and not any(B["observed"].values()),
         "locked helper schema")
    B.update({"RAW":RAW,"RADIX_BITS":RADIX_BITS,"BASE":1<<RADIX_BITS,"CAPS":dict(CAPS)})
    f = {k:v.decode("utf-8") for k,v in pinned.items()}
    before = B["before"]
    tc = f[NS+"TimeCarry"]
    need(before(tc,"def quadraticRawTapeProduct (p q : QuadraticTimeTapes) : Fin 7→Expr :=",
                "def quadraticTapeProductExpr")==J["RAW_RADICAL"] and
         before(tc,"def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
                "def quadraticTapeCarryCheck")==J["FOLD"],
         "stock raw/fold text mismatch")
    h = f[INGRESS]
    need(before(h,"def quadraticW0R12HBOneExpr : IntegerPolyRootReplay.Packing.Expr :=",
                "def quadraticW0R12HBOneLimbCheck")=="quadraticR0CrossExpr"+ARMS+"1" and
         before(h,"def quadraticW0R12HBOneLimbCheck (base : ℕ) (rem high : ZP) : Bool :=",
                "theorem quadratic_w0_r12_h_b_one_syntax_width")==
         "quadraticCrossWidthLimbCheck32base"+ARMS+"remhigh1", "wrong H.b sign or operand order")
    need(before(f[NS+"W0R0CrossAPilot"],
                "def quadraticR0CrossExpr (p q r s : QuadraticTimeTapes) (j : Fin 4) : Expr :=",
                "def quadraticR0CrossLimbCheck")==
         ".minus(quadraticTapeProductExprpqj)(quadraticTapeProductExprrsj)", "stock cross sign changed")
    a = J["left"](B,f,"Clock",258)
    b = J["right"](B,f,"Strict",735)
    c = J["tape"](B,f[NS+"W0C0StrictData"],"def quadraticW0C0StrictTape : QuadraticTimeTapes :=",
                  "\nend RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace",
                  29,29,258)
    d = J["right"](B,f,"Clock",734)
    need(all(len(p)==4 and all(len(row)==w for row in p)
             for p,w in ((a,28),(b,32),(c,29),(d,32))),"uneven H.b input lengths")
    return B,(a,b,c,d),bytes_in


def signed_coeffs(B,a,b,c,d):
    mul,guard = B["mul"],B["guard"]
    raw = [0]*RAW
    for outer,p,q in ((1,a,b),(-1,c,d)):
        for i,j,z in TERMS:
            positive = outer==z
            for e,x in enumerate(p[i]):
                for f,y in enumerate(q[j]):
                    xy = mul(x,y)
                    raw[e+f] = guard(raw[e+f]+(xy if positive else -xy))
    need(all(abs(x).bit_length()<=1001 for x in raw),"H.b coefficient cap")
    rem,high = raw[:N],raw[N:]
    need((len(rem),len(high))==(32,28),"fixed 32+28 split")
    return rem,high


def packed_reference(B,a,b,c,d,rem,high):
    mul,total,guard,norm,pack = (B[k] for k in ("mul","total","guard","norm","pack"))
    pa,pb,pc,pd = [[pack(row) for row in p] for p in (a,b,c,d)]

    def limb(p,q):
        # Independent grouped raw degrees: z^5 contributes -z.
        r1 = total((mul(p[i],q[1-i],True) for i in (0,1)),True)
        r5 = total((mul(p[i],q[5-i],True) for i in (2,3)),True)
        return guard(r1-r5,True)

    lhs = guard(limb(pa,pb)-limb(pc,pd),True)
    rhs = total((pack(rem),B["packshift"](pack(high),N)),True)
    need(lhs==rhs,"independent signed packed H.b comparison")
    na,nb,nc,nd = [[norm(row) for row in p] for p in (a,b,c,d)]
    src = total(mul(p[i],q[j]) for p,q in ((na,nb),(nc,nd)) for i,j,_ in TERMS)
    bound = total((src,norm(rem),norm(high)))
    need(bound<B["BASE"] and bound.bit_length()<=1007,"combined source plus target radix bound")
    return bound.bit_length()


def emit(B,rem,high):
    return f"""module

public import RKCert.ReviewedNative.{INGRESS}

@[expose] public section

/-! Data only: H.b radical limb 1, exact 32 retained plus 28 high
time slots. No equality or other limb is asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R12HBOneBase : ℕ := {hex(B["BASE"])}

def quadraticW0R12HBOneRemainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R12HBOneCarry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--selector",required=True,action="append",choices=("h-b-one",))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(args.selector==["h-b-one"],"one fixed H.b selector")
    need(args.repo.is_absolute() and args.repo.is_dir() and not args.repo.is_symlink(),
         "canonical absolute repo required")
    out = args.out
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink()
         and not os.path.lexists(out),"isolated absent output required")
    B,tapes,bytes_in = reuse(args.repo)
    rem,high = signed_coeffs(B,*tapes)
    bound = packed_reference(B,*tapes,rem,high)
    need(tuple(B["observed"][k] for k in ("scalar_products","packed_products","exact_divisions"))==
         (7304,552,0),"fixed H.b limb-1 product counts")

    data = emit(B,rem,high)
    order = f"{sha(data)}  {PREFIX}{LEAF}\n".encode("ascii")
    rec = {"selector":"h-b-one","scope":"H.b radical limb 1 only, no Lean, other H limb, dot or target",
           "generator_sha256":sha(Path(__file__).read_bytes()),
           "input_pins":{PREFIX+k+".lean":h for k,h in PINS.items()},"helper_pins":HELPERS,
           "input_total_bytes":bytes_in,"signed_expression":"U.c*R.a - U.a*R.c","radical_limb":1,
           "raw_radical_fold":[[1,1],[5,-1]],"radix_exponent":RADIX_BITS,
           "input_coefficient_bits":[258,735,258,734],"output_coefficient_bit_cap":1001,
           "strict_bound_bits":bound,"time_widths":[28,32,29,32,60,32,28],
           "U_scale":"2*D","R_scale":"2*D^6","external_scale_multiplies":0,
           "caps":CAPS,"observed":B["observed"],"lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt = (json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt)<=CAPS["output_total_bytes"],"output cap")
    out.mkdir(exist_ok=False)
    for name,raw in ((LEAF,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as stream:
            stream.write(raw)
    print(json.dumps({"selector":"h-b-one","observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__ == "__main__":
    main()
