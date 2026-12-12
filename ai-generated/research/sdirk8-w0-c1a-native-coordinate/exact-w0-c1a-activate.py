#!/usr/bin/env python3
"""One exact signed c1.a packet for the W=0 literal chart.

Read the already checked negative c3.a short weights verbatim and
reify only the original P1 input. No upper power, time carry, or
other coordinate is read or calculated.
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
WEIGHT_DIR = "ai-generated/research/sdirk8-w0-c3a-native-coordinate/"
WEIGHT_RECEIPT = WEIGHT_DIR+"receipt.json"
WEIGHT_RECEIPT_SHA = "4c563359c34d3ca32dbac882588b6bb68e7384afb873775afec7a9bd19f7a1bd"
WEIGHT_DRIVER_SHA = "58724b4e5f2967f1fe9f07d97cb02b0a1c61def06831b5febe49eb646781c59c"
PINS = {
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticJetLiteral":"90f0382645f74390804ad3a45af35cfb3809493e68dbc3db3817ad6f33d1578e",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0TapeInput":"94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticR0JPacket":"8d17140c622f3ca9e24007b7fa7ebdb2581cfe477f3069e312d5430ea5386d30",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1Support":"81bf417011436e25a871240a3234c534c35eabb94003559d8bc79de90b56b87c",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticR0C1ProjectionBank":"497721b009797e1941a4ec7e35abd00598905e4f23f721c01696b51c256cad4c",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1ProjectionAdapter":"62b982def4ccd60f249b55eb986cf17386b173ec20781fc2bf80ef8b06267ed5",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1StrictWeightsReuse":"4088af98859a77d03afaa7e34cba58b318e82a747108e9f29557224398d8d5f6",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3StrictData":"45858a108c53bba9cd0b6e2e7718cdd5b201477c499df6493372dfdd921f6621",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3StrictWeightsRead":"529bfbd82399fa5f74ad6018f8bd28a3a74f5c32ea0a85305ef7cd9920971343",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticScaledExterior":"11b0ef7c0cef0d4980279eda13f39eea4512a1e8d9a27c72c857c922907b9b35",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry":"a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "SDIRK8CleanOpeningArchiveNormalizedColumns":"dc6ca2af1868e29ae2d0e3edc6926434f39c90315ae49eed0a3a207fd7b83830",
    "IntegerPolyRootReplay":"d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    "IntegerPolyPacking":"be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "IntegerPackedExprEquality":"6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
}
PAIRS = ((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))
SHIFTS = (4,3,2,2,1,0)
AFFINE = ((0,-4),(-4,8),(4,-4),(12,-12),(-12,8),(8,-4))
DEN, INPUT_WIDTH, WEIGHT_WIDTH, RAW, RADIX_BITS = 449821627807829572516,19,7,29,384
CAPS = {"input_file_bytes":65536,"output_total_bytes":32768,
        "scalar_products":8000,"packed_products":600,"exact_divisions":72,
        "scalar_bits":384,"packed_bits":11264}


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pinned_bytes(path, digest):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=CAPS["input_file_bytes"],
         f"bad input {path}")
    raw = path.read_bytes()
    need(len(raw)<=CAPS["input_file_bytes"] and sha(raw)==digest, f"input hash mismatch {path}")
    return raw


def helpers(repo):
    path = repo / HELPER
    raw = pinned_bytes(path,HELPER_SHA)
    old = json.loads(pinned_bytes(repo / HELPER_RECEIPT,HELPER_RECEIPT_SHA))
    w = json.loads(pinned_bytes(repo / WEIGHT_RECEIPT,WEIGHT_RECEIPT_SHA))
    need(old["generator_sha256"]==HELPER_SHA and
         w["selector"]=="c3a" and w["generator_sha256"]==WEIGHT_DRIVER_SHA and
         w["lean_sha256"]==PINS[NS+"W0C3StrictData"] and
         w["locked_c2b_helper_sha256"]==HELPER_SHA and
         w["locked_c2b_receipt_sha256"]==HELPER_RECEIPT_SHA and
         (w["stored_weight_sign"],w["outer_program_sign"],w["stock_column_sign"])==(-1,-1,1),
         "immutable short-weight/helper ancestry mismatch")
    B = {"__name__":"_rk_w0_c1a_locked_helpers","__file__":str(path)}
    exec(compile(raw,str(path),"exec"),B)
    need((B["NS"],B["PREFIX"],B["DEN"],B["PAIRS"],B["SHIFT"])==(NS,PREFIX,DEN,PAIRS,SHIFTS)
         and not any(B["observed"].values()), "locked helper schema mismatch")
    B.update({"CAPS":dict(CAPS),"RAW":RAW,"RADIX_BITS":RADIX_BITS,"BASE":1<<RADIX_BITS})
    return B


def paid_weights(B, text, label, width):
    start = f"def quadraticW0{label}Weights : Fin 6→Fin 2→ZP :="
    stop = f"def quadraticW0{label}Remainder : QuadraticTimeTapes :="
    body = B["before"](text,start,stop)
    integer = r"-?0x[0-9a-f]{1,12}"
    limb = r"\[(?:"+integer+",){"+str(width-1)+"}"+integer+r"\]"
    pairs = re.findall(r"!\[("+limb+"),("+limb+r")\]",body)
    need(len(pairs)==6 and body=="!["+",".join("!["+",".join(row)+"]" for row in pairs)+"]",
         "bad immutable short-weight block")
    bank = [[[int(x,16) for x in limb_text[1:-1].split(",")] for limb_text in row] for row in pairs]
    need(all(abs(x).bit_length()<=46 for row in bank for a in row for x in a),
         "short-weight input bit cap")
    return bank


def primary(B, p1, w):
    mul,guard,total = (B[k] for k in ("mul","guard","total"))
    out = [[0]*RAW for _ in range(4)]
    for i,(alpha,beta) in enumerate(AFFINE):
        J = [[mul(beta,x) for x in limb] for limb in p1]
        J[0][0] = guard(J[0][0]+mul(alpha,DEN))
        omega = B["primary_omega"](J)
        for e,(r,s) in enumerate(zip(*w[i])):
            shift = SHIFTS[i]+e
            dr = guard(r+r)
            need(shift+INPUT_WIDTH<=RAW,"unexpected primary raw support")
            for h in range(4):
                for k in range(INPUT_WIDTH):
                    j = shift+k
                    out[h][j] = total((out[h][j],mul(dr,J[h][k]),mul(s,omega[h][k])))
    return out


def packed_right_wedges(B, p1):
    # This reference uses the stock shifted baseHop exterior with
    # D*reducedClock, not the affine table or primary pair limbs.
    mul,guard,ps = (B[k] for k in ("mul","guard","packshift"))
    hop = ((-1,3),(3,2),(-3,1),(1,0))
    rows = [[0]*4 for _ in range(4)]
    for h,T in enumerate(B["pack"](limb) for limb in p1):
        d = DEN if h==0 else 0
        rows[0][h] = ps(guard(T-d,True),2)
        rows[1][h] = ps(guard(mul(3,d,True)-mul(2,T,True),True),1)
        rows[2][h] = guard(T-mul(2,d,True),True)
    out = []
    for i,j in PAIRS:
        a,ea = hop[i]
        b,eb = hop[j]
        out.append([mul(4,guard(ps(mul(a,rows[j][h],True),ea)-
                                  ps(mul(b,rows[i][h],True),eb),True),True) for h in range(4)])
    return out


def exact_compare(B, p1, w, tape):
    mul,guard,total,norm,pack = (B[k] for k in ("mul","guard","total","norm","pack"))
    independent = packed_right_wedges(B,p1)
    omegas = [B["packed_omega"](q) for q in independent]
    packed_weights = [(pack([guard(r+r) for r in a]),pack(b)) for a,b in w]
    weights_norm = [(guard(norm(a)+norm(a)),norm(b)) for a,b in w]
    Pnorm = [norm(x) for x in p1]
    Jnorm = [[total((mul(abs(alpha),DEN if h==0 else 0),mul(abs(beta),Pnorm[h])))
              for h in range(4)] for alpha,beta in AFFINE]
    Onorm = [[total((b,d)),total((mul(9,a),c)),total((b,mul(9,d))),total((a,c))]
             for a,b,c,d in Jnorm]
    bits = []
    for h in range(4):
        lhs = total((total((mul(r,independent[i][h],True),mul(s,omegas[i][h],True)),True)
                     for i,(r,s) in enumerate(packed_weights)),True)
        need(lhs==pack(tape[h]),f"independent signed packed mismatch in limb {h}")
        source_norm = total(total((mul(r,Jnorm[i][h]),mul(s,Onorm[i][h])))
                            for i,(r,s) in enumerate(weights_norm))
        bound = total((source_norm,norm(tape[h])))
        need(bound<B["BASE"],f"strict actual expression norm bound in limb {h}")
        bits.append(bound.bit_length())
    return bits


def emit(B, tape):
    atom = B["fmt_vec"](B["fmt_list"](r) for r in tape)
    return f"""module

public import RKCert.ReviewedNative.{NS}TimeCarry

@[expose] public section

/-! Data only: four plain signed c1.a tapes. The existing
negative C3 strict weights are not repeated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0C1StrictBase : ℕ := {hex(B["BASE"])}

def quadraticW0C1StrictTape : QuadraticTimeTapes :=
  {atom}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--selector", required=True, action="append", choices=("c1a",))
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    need(args.selector==["c1a"],"exactly one c1.a invocation required")
    out = args.out
    need(args.repo.is_absolute() and args.repo.is_dir(),"canonical absolute repo required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and
         not os.path.lexists(out),"output must be absolute, isolated and absent")
    B = helpers(args.repo)
    need(len(PINS)==15,"wrong selected exact Lean source pin count")
    files = {k:pinned_bytes(args.repo/(PREFIX+k+".lean"),h).decode("utf-8") for k,h in PINS.items()}
    actual = B["before"](files[NS+"R0JPacket"],"def quadraticC1AffineCoeffs : Fin 6→ℤ×ℤ :=",
                        "def quadraticC1JExpr")
    need(actual=="!["+",".join(f"({a},{b})" for a,b in AFFINE)+"]","stock affine shape mismatch")
    w = paid_weights(B,files[NS+"W0C3StrictData"],"C3Strict",WEIGHT_WIDTH)
    p1 = B["original_tape"](files[NS+"JetLiteral"],files[NS+"W0TapeInput"])
    need(len(p1)==4 and all(len(r)==INPUT_WIDTH for r in p1),"bad canonical P1 width")
    tape = primary(B,p1,w)
    need(len(tape)==4 and all(len(r)==RAW for r in tape),"bad exact target width")
    bounds = exact_compare(B,p1,w,tape)
    need(B["observed"]["exact_divisions"]==72,"unexpected denominator division count")
    data = emit(B,tape)
    leaf = NS+"W0C1StrictData.lean"
    order = f"{sha(data)}  {PREFIX}{leaf}\n".encode("ascii")
    receipt = {
        "selector":"c1a","scope":"one exact candidate only; no Lean, time carry, or determinant",
        "generator_sha256":sha(Path(__file__).read_bytes()),"locked_helper_sha256":HELPER_SHA,
        "locked_helper_receipt_sha256":HELPER_RECEIPT_SHA,"source_weight_receipt_sha256":WEIGHT_RECEIPT_SHA,
        "input_pins":{PREFIX+k+".lean":h for k,h in PINS.items()},
        "weight_source":"immutable c3.a negative short weights; verbatim",
        "weight_slots":[6,2,7],"stored_weight_sign":-1,"outer_program_sign":1,"stock_column_sign":-1,
        "denominator":DEN,"input_denominator_power":1,"clear_radical_factor":2,
        "widths":[19,7,29],"radix_exponent":RADIX_BITS,"strict_bound_bits":bounds,
        "carry_slots":0,"caps":CAPS,"observed":B["observed"],"lean_sha256":sha(data),
        "order_sha256":sha(order),
    }
    receipt_bytes = (json.dumps(receipt,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt_bytes)<=CAPS["output_total_bytes"],"total output byte cap")
    out.mkdir(exist_ok=False)
    for n,raw in ((leaf,data),("ORDER.sha256",order),("receipt.json",receipt_bytes)):
        with (out/n).open("xb") as f:
            f.write(raw)
    print(json.dumps({"selector":"c1a","observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt_bytes)},sort_keys=True))


if __name__ == "__main__":
    main()
