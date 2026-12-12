#!/usr/bin/env python3
"""One fixed radical limb (1) of bare A*C3.a+B*C3.b+C*C3.c.

The twelve cross remainders and three column-three tapes already exist.
Do not rebuild a cross, a column, or any time power. No third-column
scaling, target matching, other dot limb, or earlier generator main.
"""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
HELPER = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py"
HELPER_SHA = "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9"
HELPER_RECEIPT = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/receipt.json"
HELPER_RECEIPT_SHA = "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4"
PINS = {
    "IntegerPackedExprEquality": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "IntegerPolyPacking": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "IntegerPolyRootReplay": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3ClockData": "200142355c7d781995a7493d79b4f2ed3241bad24ddfcae3b3bc5cba3ed0f5a9",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3MassData": "8480937b559b85b2a7a5318b6c0ec3aeb6ced6da6b9b995451df9d582a2e042a",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3StrictData": "45858a108c53bba9cd0b6e2e7718cdd5b201477c499df6493372dfdd921f6621",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossAChecked": "ec3c50d4613ba867188ef3b0acb2960a813dd19b061df3b5062522013e2ad5f7",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossAOneData": "93f5427aca881ba3eafbb2693e31e5191c9fb8f9187cdc15b028c15c256030f6",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossAThreeData": "e0f8f9e5b5c55a77ba7736b19b1e2510c8ece320ed7cc2ab10f56afd7eca5c28",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossATwoData": "b895fadddc981d88a2dc394e02e3716cf4aa58a3d20a99c4c03a12ab5f3d78e3",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossAZeroData": "18c04964ae61c06882046adabcd436389f862568f1dc69b39a9da4d5cc94bf8d",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossBChecked": "4a5fc98c060135c0bb30946b64e0accd490ebc0bf8224cb675aefa4d78f2bfe1",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossBOneData": "c6e5d2c2bfe02adcfe4f384e52b260796b4edcfbc948df6aea4bf475a006ca49",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossBThreeData": "581bd13c794a97a63c2716e3e6d7e3797de590e873d349a3154d5b2de5403c50",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossBTwoData": "ad5f5c4c5479d6465405f307c3538108158ec15b7c434f12bf8fd618c1fba4ca",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossBZeroData": "2f27711b8a4f1190a7bb5180e7ad804b06630ef9dac6b710c81da273f642d883",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossCChecked": "5bbd6f260030f360a46f8fd52163141ab9bce195a1c0a9a452c460e3f5e0e514",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossCOneData": "e23dd5cffc5bff1887ca9f5af1cb8aebdb2f01baf9981cac3a568fc828166e7b",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossCThreeData": "35463db7ff849de3fe7c049f39977a149441fe4f6b978026bd30838fa80f2f15",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossCTwoData": "0a61ad4ea572a5f874f71f2da24d5f08bf1766d39b066dc78d878472f04d7070",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossCZeroData": "e031eb5c176e300adfb6b07749f1c0079813d0c491ecb6939fe270455cd92dfd",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotAssembly": "679d4332bdd606d934a913e6844d51d44fc674209ae5359f84e81756fa1e01aa",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotRead": "fab7d258c024c61634c588460bee1fd084ce77eb36fad2ca61000c8ffa5d3f5b",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0TapeAssembly": "e0bea679a742c968113a314e4879cbe04648f7a7cf9917f4a74110a8e6b734e4",
    "ThreeBilinearSegre": "b8f68398dd605f64c9fb8861f077b90b5233190da2a656792bae1f08cf8664fe",
}
LABELS = ("Zero","One","Two","Three")
LEFT_NORM_BITS = ((961,959,964,963),(960,959,964,962),(961,960,965,963))
RIGHT_BITS = (696,700,700)
WIDTH, RAW, RADIX_BITS = 33,65,1680
CAPS = {"input_file_bytes":65536,"input_total_bytes":524288,"output_total_bytes":49152,
        "scalar_products":13200,"packed_products":880,"exact_divisions":0,
        "scalar_bits":1680,"packed_bits":109200}
FLAT = ((0,1,1),(1,0,1),(2,3,-1),(3,2,-1))
FOLD_TEXT = ("letc:=quadraticRawTapeProductpq"
             "![.minus(.minus(c0)(c4))(.coeff10(c6)),.minus(c1)(c5),"
             ".plus(.plus(c2)(.coeff10(c4)))(.coeff99(c6)),.plus(c3)(.coeff10(c5))]")
LEFT_TEXT = "![quadraticW0R0CrossACheckedTape,quadraticW0R0CrossBCheckedTape,quadraticW0R0CrossCCheckedTape]"
RIGHT_TEXT = "![quadraticW0C3StrictRemainder,quadraticW0C3MassRemainder,quadraticW0C3ClockRemainder]"
CHECK_TEXT = "quadraticR0DotLimbCheckquadraticW0R0DotLeftquadraticW0R0DotRightjbaseremhigh"
DOT_TEXT = (".plus(.plus(quadraticTapeProductExpr(p0)(q0)j)(quadraticTapeProductExpr(p1)(q1)j))"
            "(quadraticTapeProductExpr(p2)(q2)j)")


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path, expected):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= CAPS["input_file_bytes"],
         f"bad input {path}")
    raw = path.read_bytes()
    need(len(raw) <= CAPS["input_file_bytes"] and sha(raw) == expected, f"input hash mismatch {path}")
    return raw


def locked(repo):
    path = repo / HELPER
    raw = pin(path,HELPER_SHA)
    prior = pin(repo/HELPER_RECEIPT,HELPER_RECEIPT_SHA)
    rec = json.loads(prior)
    need(rec["selector"] == "W0 doubled signed c2.b only" and rec["generator_sha256"] == HELPER_SHA,
         "immutable utility ancestry mismatch")
    B = {"__name__":"_rk_w0_r0_dot_one_utility","__file__":str(path)}
    exec(compile(raw,str(path),"exec"),B)
    need(B["NS"] == NS and B["PREFIX"] == PREFIX and B["N"] == WIDTH and
         not any(B["observed"].values()), "utility schema or counter mismatch")
    B.update({"CAPS":dict(CAPS),"RAW":RAW,"RADIX_BITS":RADIX_BITS,"BASE":1<<RADIX_BITS})
    return B,len(raw)+len(prior)


def links(B,files):
    between = B["before"]
    actual = files[NS+"W0R0DotAssembly"]
    generic = files[NS+"W0R0DotRead"]
    need(between(actual,"def quadraticW0R0DotLeft : Fin 3→QuadraticTimeTapes :=",
        "def quadraticW0R0DotRight") == LEFT_TEXT, "wrong left cross order")
    need(between(actual,"def quadraticW0R0DotRight : Fin 3→QuadraticTimeTapes :=",
        "def quadraticW0R0DotLimbCheck") == RIGHT_TEXT, "wrong right column order")
    need(between(actual,"def quadraticW0R0DotLimbCheck (j : Fin 4) (base : ℕ) (rem high : ZP) : Bool :=",
        "variable {R : Type*} [CommRing R]") == CHECK_TEXT, "wrong selected check")
    need(between(generic,"def quadraticR0DotExpr (p q : Fin 3→QuadraticTimeTapes) (j : Fin 4) : Expr :=",
        "def quadraticR0DotLimbCheck") == DOT_TEXT, "wrong dot expression")
    need(between(files[NS+"TimeCarry"],
        "def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
        "def quadraticTapeCarryCheck") == FOLD_TEXT, "wrong stock quartic fold")


def cross_row(B,files,key,label,bits):
    root = f"quadraticW0R0Cross{key}{label}"
    body = B["before"](files[NS+"W0R0Cross"+key+label+"Data"],
                       f"def {root}Remainder : ZP :=",f"def {root}Carry : ZP :=")
    need(body.startswith("[") and body.endswith("]"), "bad immutable cross row delimiters")
    vals = body[1:-1].split(",")
    need(len(vals) == WIDTH and all(re.fullmatch(r"-?0x[0-9a-f]{1,242}",s) for s in vals),
         "bad immutable cross row width/token")
    row = [int(s,16) for s in vals]
    need(B["norm"](row).bit_length() <= bits, "cross row L1 cap")
    return row


def load_tapes(B,files):
    left = [[cross_row(B,files,key,label,bits) for label,bits in zip(LABELS,bank)]
            for key,bank in zip("ABC",LEFT_NORM_BITS)]
    right = []
    for key,bits in zip(("Strict","Mass","Clock"),RIGHT_BITS):
        bank = B["paid_tape"](files[NS+"W0C3"+key+"Data"],"C3"+key,bits//4)
        need(len(bank) == 4 and all(len(row) == WIDTH for row in bank)
             and all(abs(v).bit_length() <= bits for row in bank for v in row),
             "column-three row cap")
        right.append(bank)
    return left,right


def primary(B,left,right):
    mul,guard = B["mul"],B["guard"]
    out = [0]*RAW
    for p,q in zip(left,right):
        for i,j,sign in FLAT:
            for e,x in enumerate(p[i]):
                for f,y in enumerate(q[j]):
                    a = mul(x,y)
                    out[e+f] = guard(out[e+f]+(a if sign==1 else -a))
    return out[:WIDTH],out[WIDTH:]


def independent(B,left,right,rem,high):
    mul,total,guard,norm = (B[k] for k in ("mul","total","guard","norm"))
    lpack,rpack = ([[B["pack"](row) for row in bank] for bank in tapes] for tapes in (left,right))

    def raw(p,q,n):
        return total((mul(p[i],q[n-i],True) for i in range(4) if 0<=n-i<4),True)

    expr = total((guard(raw(p,q,1)-raw(p,q,5),True) for p,q in zip(lpack,rpack)),True)
    split = total((B["pack"](rem),B["packshift"](B["pack"](high),WIDTH)),True)
    need(expr == split, "independent grouped signed packed dot mismatch")

    ln,rn = ([[norm(row) for row in bank] for bank in tapes] for tapes in (left,right))
    syntactic = total(mul(p[i],q[n-i]) for p,q in zip(ln,rn)
                      for n in (1,5) for i in range(4) if 0<=n-i<4)
    bound = total((syntactic,norm(rem),norm(high)))
    need(bound.bit_length() <= 1673 and bound < B["BASE"], "dot syntax plus split norm cap")
    return bound.bit_length()


def emit(B,rem,high):
    return f"""module

public import RKCert.ReviewedNative.{NS}W0R0DotAssembly

@[expose] public section

/-! Data only: radical limb 1 of the bare determinant dot,
with 33 retained and 32 exact high slots. No equality asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R0DotOneBase : ℕ := {hex(B["BASE"])}

def quadraticW0R0DotOneRemainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R0DotOneCarry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--selector",required=True,action="append",choices=("dot-one",))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(args.selector == ["dot-one"], "one fixed dot-one selector required")
    out = args.out
    need(args.repo.is_absolute() and args.repo.is_dir(), "absolute canonical repo required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink()
         and not os.path.lexists(out), "absolute isolated absent output required")
    B,total_bytes = locked(args.repo)
    need(len(PINS) == 26, "fixed dot input pin count")
    files = {}
    for key,digest in PINS.items():
        raw = pin(args.repo/(PREFIX+key+".lean"),digest)
        total_bytes += len(raw)
        need(total_bytes <= CAPS["input_total_bytes"], "aggregate input byte cap")
        files[key] = raw.decode("utf-8")
    links(B,files)
    left,right = load_tapes(B,files)
    rem,high = primary(B,left,right)
    need(len(rem)==33 and len(high)==32 and
         all(abs(x).bit_length() <= 1667 for x in rem+high), "candidate split width or coefficient cap")
    bound = independent(B,left,right,rem,high)
    need((B["observed"]["scalar_products"],B["observed"]["packed_products"],
          B["observed"]["exact_divisions"]) == (13080,869,0), "wrong fixed dot operation count")

    data = emit(B,rem,high)
    leaf = NS+"W0R0DotOneData.lean"
    order = f"{sha(data)}  {PREFIX}{leaf}\n".encode("ascii")
    record = {"selector":"dot-one","scope":"bare determinant dot, radical limb 1 only",
              "generator_sha256":sha(Path(__file__).read_bytes()),"helper_sha256":HELPER_SHA,
              "helper_receipt_sha256":HELPER_RECEIPT_SHA,
              "input_pins":{PREFIX+k+".lean":h for k,h in PINS.items()},"input_total_bytes":total_bytes,
              "left_norm_bits":LEFT_NORM_BITS,"right_coefficient_bits":RIGHT_BITS,
              "signed_expression":"A*C3.a + B*C3.b + C*C3.c","time_widths":[33,33,65,33,32],
              "radical_limb":1,"radical_fold":[[1,1],[5,-1]],"radix_exponent":RADIX_BITS,
              "coefficient_bound_bits":1667,"strict_bound_bits":bound,"caps":CAPS,"observed":B["observed"],
              "lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt = (json.dumps(record,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt) <= CAPS["output_total_bytes"], "aggregate output cap")
    out.mkdir(exist_ok=False)
    for name,blob in ((leaf,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as f:
            f.write(blob)
    print(json.dumps({"selector":"dot-one","observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__ == "__main__":
    main()
