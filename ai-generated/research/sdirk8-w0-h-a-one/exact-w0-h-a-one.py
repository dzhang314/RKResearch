#!/usr/bin/env python3
"""Exact W=0 peeled H.a, radical limb 1 only: U.b*R.c - U.c*R.b.

The positive U polars already include 2D. The positive R polars are the
paid column-3 2D^6 remainders. Read exactly those four tapes and clip
R to 32 slots before any product. No other H limb, dot, target or scale.
"""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
INGRESS = NS+"W0R12HCrossOne"
LEAF = INGRESS+"Data.lean"
ENGINE = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py"
ENGINE_SHA = "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9"
ENGINE_RECEIPT = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/receipt.json"
ENGINE_RECEIPT_SHA = "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4"
PINS = {
    NS+"W0R12HCrossOne": "dc43fb2222ea8d476545eab6d012089a078f4a4864e67b4b7028a015ad72bb63",
    NS+"W0C0MassData": "00c4f5f18b36f0c6c31186833e89a22a3846f52d4756e610e29272cfc6274820",
    NS+"W0C0ClockData": "8091ea6f7e0d2601af97333c02351e22184669e23039984965d8745690dc9615",
    NS+"W0C3MassData": "8480937b559b85b2a7a5318b6c0ec3aeb6ced6da6b9b995451df9d582a2e042a",
    NS+"W0C3ClockData": "200142355c7d781995a7493d79b4f2ed3241bad24ddfcae3b3bc5cba3ed0f5a9",
    NS+"W0C0MassChecked": "2b0e3f34b2b80480c2b3db754d5347649357445d64dcda794166282da873ac5a",
    NS+"W0C0ClockChecked": "23389a2bfaa3c081ffbb439064fecb29c56ba34a3721ac2c8d37b86d024152d1",
    NS+"W0C3MassChecked": "4a55c43c20cb24ce627820660358b0cb4e9793613da62f0fb1d091929b8386c1",
    NS+"W0C3ClockChecked": "793f7bac529df82e6ae0c1184180d5533865a24b0e53f24b269202c0156cbeab",
    NS+"W0R0CrossAPilot": "a33dcb8c5ff9e3f91c559ca86de7854f84c0f7ae19b7710b761455bc3a8a15e0",
    NS+"TimeCarry": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "IntegerChunkedBezout": "8eba42b642704d515f6b86ce680dc8be232e40482f97e7e6e63bc62f27293b8f",
    "IntegerPackedExprEquality": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "IntegerPolyPacking": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "IntegerPolyRootReplay": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
}
N, RAW, RADIX_BITS = 32, 59, 1024
CAPS = {
    "input_file_bytes":32768, "input_total_bytes":131072, "output_total_bytes":24576,
    "scalar_products":7176, "packed_products":547, "exact_divisions":0,
    "scalar_bits":1007, "packed_bits":60416,
}
TERMS = ((0,1,1),(1,0,1),(2,3,-1),(3,2,-1))
SIGNED = ("quadraticCrossWidthLimbCheck32base"
          "quadraticW0C0MassTape(quadraticTapePrefix32quadraticW0C3ClockRemainder)"
          "quadraticW0C0ClockTape(quadraticTapePrefix32quadraticW0C3MassRemainder)remhigh1")
FOLD = ("letc:=quadraticRawTapeProductpq"
        "![.minus(.minus(c0)(c4))(.coeff10(c6)),.minus(c1)(c5),"
        ".plus(.plus(c2)(.coeff10(c4)))(.coeff99(c6)),.plus(c3)(.coeff10(c5))]")
RAW_RADICAL = ("letc:=quadraticTapeLeafProductpq"
               "![c00,.plus(c01)(c10),.plus(.plus(c02)(c11))(c20),"
               ".plus(.plus(.plus(c03)(c12))(c21))(c30),"
               ".plus(.plus(c13)(c22))(c31),.plus(c23)(c32),c33]")


def need(ok, message):
    if not ok:
        raise SystemExit(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path, digest):
    need(path.is_file() and not path.is_symlink() and
         path.stat().st_size <= CAPS["input_file_bytes"], f"bad input {path}")
    raw = path.read_bytes()
    need(len(raw) <= CAPS["input_file_bytes"] and sha(raw) == digest, f"pin mismatch {path}")
    return raw


def load_inputs(repo):
    need(len(PINS) == 15 and INGRESS in PINS, "wrong sealed Lean input count")
    raw = {k:pin(repo/(PREFIX+k+".lean"),v) for k,v in PINS.items()}
    engine = pin(repo/ENGINE,ENGINE_SHA)
    receipt = pin(repo/ENGINE_RECEIPT,ENGINE_RECEIPT_SHA)
    nbytes = sum(len(v) for v in raw.values())+len(engine)+len(receipt)
    need(nbytes <= CAPS["input_total_bytes"], "total pinned ingress byte cap")
    rec = json.loads(receipt)
    need(rec["generator_sha256"] == ENGINE_SHA and
         rec["selector"] == "W0 doubled signed c2.b only", "locked pack helper ancestry")
    B = {"__name__":"_rk_w0_h_a_one_packing_only","__file__":str(repo/ENGINE)}
    exec(compile(engine,str(repo/ENGINE),"exec"),B)
    need((B["NS"],B["PREFIX"],B["N"]) == (NS,PREFIX,33)
         and set(B["observed"]) == {"scalar_products","packed_products","exact_divisions",
                                    "scalar_bits","packed_bits"}
         and not any(B["observed"].values()), "locked pack helper shape")
    f = {k:v.decode("utf-8") for k,v in raw.items()}
    before = B["before"]
    t = f[NS+"TimeCarry"]
    need(before(t,"def quadraticRawTapeProduct (p q : QuadraticTimeTapes) : Fin 7→Expr :=",
                "def quadraticTapeProductExpr") == RAW_RADICAL and
         before(t,"def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
                "def quadraticTapeCarryCheck") == FOLD, "stock raw/fold stencil changed")
    h = f[INGRESS]
    need(before(h,"def quadraticTapePrefix (width : ℕ) (p : QuadraticTimeTapes) : QuadraticTimeTapes :=",
                "def quadraticCrossWidthLimbCheck") == "funi=>(pi).takewidth" and
         before(h,"(rem high : ZP) (j : Fin 4) : Bool :=",
                "def quadraticW0R12HAOneLimbCheck") ==
         "equalCheckbase(quadraticR0CrossExprpqrsj)(.plus(.atomrem)(.times(.atom(shift[1]width))(.atomhigh)))"
         and before(h,"def quadraticW0R12HAOneLimbCheck (base : ℕ) (rem high : ZP) : Bool :=",
                    "variable {R : Type*} [CommRing R]") == SIGNED, "stock signed H ingress changed")
    need(before(f[NS+"W0R0CrossAPilot"],
                "def quadraticR0CrossExpr (p q r s : QuadraticTimeTapes) (j : Fin 4) : Expr :=",
                "def quadraticR0CrossLimbCheck") ==
         ".minus(quadraticTapeProductExprpqj)(quadraticTapeProductExprrsj)", "stock cross sign changed")
    B.update({"CAPS":dict(CAPS),"RAW":RAW,"RADIX_BITS":RADIX_BITS,"BASE":1<<RADIX_BITS})
    return B,f,nbytes


def tape(B,text,start,stop,original,keep,bits):
    rows = B["rows_of"](B["before"](text,start,stop),"",4)
    out = []
    token = re.compile(rf"-?0x[0-9a-f]{{1,{(bits+3)//4}}}")
    for row in rows:
        coeffs = row.split(",")
        need(len(coeffs) == original and all(token.fullmatch(x) for x in coeffs),
             f"wrong signed tape shape at {start}")
        data = [int(x,16) for x in coeffs[:keep]]
        need(len(data) == keep and all(abs(x).bit_length() <= bits for x in data),
             f"signed tape coefficient cap at {start}")
        out.append(data)
    return out


def left(B,f,label,bits):
    return tape(B,f[NS+"W0C0"+label+"Data"],f"def quadraticW0C0{label}Tape : QuadraticTimeTapes :=",
                "\nend RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace",
                28,28,bits)


def right(B,f,label,bits):
    return tape(B,f[NS+"W0C3"+label+"Data"],f"def quadraticW0C3{label}Remainder : QuadraticTimeTapes :=",
                f"def quadraticW0C3{label}Carry : QuadraticTimeTapes :=",33,32,bits)


def signed_coefficients(B,a,b,c,d):
    mul,guard = B["mul"],B["guard"]
    coeff = [0]*RAW
    for outer,p,q in ((1,a,b),(-1,c,d)):
        for i,j,s in TERMS:
            positive = outer == s
            for e,x in enumerate(p[i]):
                for f,y in enumerate(q[j]):
                    prod = mul(x,y)
                    coeff[e+f] = guard(coeff[e+f]+(prod if positive else -prod))
    need(all(abs(x).bit_length() <= 1001 for x in coeff), "cross coefficient bit cap")
    rem,high = coeff[:N],coeff[N:]
    need(len(rem) == 32 and len(high) == 27, "32/27 split")
    return rem,high


def independent_packed(B,a,b,c,d,rem,high):
    mul,total,guard,norm = (B[k] for k in ("mul","total","guard","norm"))
    A,C,D,E = [[B["pack"](row) for row in p] for p in (a,b,c,d)]

    def read(p,q):
        # Group by unreduced degree. Degree five contributes -z.
        z1 = total((mul(p[i],q[1-i],True) for i in range(2)),True)
        z5 = total((mul(p[i],q[5-i],True) for i in range(2,4)),True)
        return guard(z1-z5,True)

    lhs = guard(read(A,C)-read(D,E),True)
    rhs = total((B["pack"](rem),B["packshift"](B["pack"](high),N)),True)
    need(lhs == rhs, "independent signed packed H comparison")
    na,nb,nc,nd = [[norm(row) for row in p] for p in (a,b,c,d)]
    source_bound = total(mul(p[i],q[j]) for p,q in ((na,nb),(nc,nd)) for i,j,_ in TERMS)
    syntax_bound = total((source_bound,norm(rem),norm(high)))
    need(syntax_bound < B["BASE"] and syntax_bound.bit_length() <= 1007,
         "combined syntax norm and radix cap")
    return syntax_bound.bit_length()


def emit(B,rem,high):
    return f"""module

public import RKCert.ReviewedNative.{INGRESS}

@[expose] public section

/-! Data only: H.a radical limb 1, with 32 retained and 27 high
time coefficients. No comparison asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R12HAOneBase : ℕ := {hex(B["BASE"])}

def quadraticW0R12HAOneRemainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R12HAOneCarry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--selector",required=True,action="append",choices=("h-a-one",))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(args.selector == ["h-a-one"], "one fixed selector is required")
    need(args.repo.is_absolute() and args.repo.is_dir() and not args.repo.is_symlink(),
         "canonical absolute repo required")
    out = args.out
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink()
         and not os.path.lexists(out), "isolated absent output required")

    B,f,nbytes = load_inputs(args.repo)
    a,b = left(B,f,"Mass",259),right(B,f,"Clock",734)
    c,d = left(B,f,"Clock",258),right(B,f,"Mass",735)
    rem,high = signed_coefficients(B,a,b,c,d)
    bound = independent_packed(B,a,b,c,d,rem,high)
    need(tuple(B["observed"][k] for k in ("scalar_products","packed_products","exact_divisions"))
         == (7176,547,0), "fixed H pilot operation counts")

    data = emit(B,rem,high)
    order = f"{sha(data)}  {PREFIX}{LEAF}\n".encode("ascii")
    rec = {"selector":"h-a-one", "scope":"H.a radical limb 1 only, no Lean, other H limb, dot or target",
           "generator_sha256":sha(Path(__file__).read_bytes()),
           "input_pins":{PREFIX+k+".lean":h for k,h in PINS.items()},
           "helper_pins":{ENGINE:ENGINE_SHA,ENGINE_RECEIPT:ENGINE_RECEIPT_SHA},
           "input_total_bytes":nbytes, "observed":B["observed"],"caps":CAPS,
           "signed_expression":"U.b*R.c - U.c*R.b", "radical_limb":1,
           "raw_radical_fold":[[1,1],[5,-1]],"radix_exponent":RADIX_BITS,
           "input_coefficient_bits":[259,734,258,735],
           "output_coefficient_bit_cap":1001,"strict_bound_bits":bound,
           "time_widths":[28,32,28,32,59,32,27],
           "U_scale":"2*D", "R_scale":"2*D^6", "external_scale_multiplies":0,
           "lean_sha256":sha(data), "order_sha256":sha(order)}
    receipt = (json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt) <= CAPS["output_total_bytes"], "output byte cap")
    out.mkdir(exist_ok=False)
    for name,raw in ((LEAF,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as f:
            f.write(raw)
    print(json.dumps({"selector":"h-a-one","observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__ == "__main__":
    main()
