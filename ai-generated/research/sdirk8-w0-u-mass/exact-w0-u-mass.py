#!/usr/bin/env python3
"""One positive U mass-polar coordinate of the original W=0 chart.

Read only the paid C2 mass weights and reify original P1 once. Call
immutable plain-J helper routines under non-main names. No old output,
C0 strict/clock, H, high time carry or determinant computation.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
A_ENGINE = "ai-generated/research/sdirk8-w0-c1a-native-coordinate/exact-w0-c1a-activate.py"
A_SHA = "2da07901817caf53ceae8a64c42d72d56165da14581dd72589b480f9e1e2dd78"
B_ENGINE = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py"
B_SHA = "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9"
B_RECEIPT = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/receipt.json"
B_RECEIPT_SHA = "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4"
PINS = {
    "IntegerPackedExprEquality": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "IntegerPolyPacking": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "IntegerPolyRootReplay": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticJetLiteral": "90f0382645f74390804ad3a45af35cfb3809493e68dbc3db3817ad6f33d1578e",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticR0C1ProjectionBank": "497721b009797e1941a4ec7e35abd00598905e4f23f721c01696b51c256cad4c",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticR0JPacket": "8d17140c622f3ca9e24007b7fa7ebdb2581cfe477f3069e312d5430ea5386d30",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticR0MassPolarBank": "7d85ac5e71dd2caed27bdb0335028cc8ab1d3085eeebf478a7eaea6becfea582",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticR0StrictBank": "bd21ac05f1914003cec83582e6ee7eb02481e38ab169aa109d676fe84547790e",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticScaledExterior": "11b0ef7c0cef0d4980279eda13f39eea4512a1e8d9a27c72c857c922907b9b35",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C0JProjection": "bd1ab5f6a88d022cf1c5bedf67323006d6e78f8fbcdea49bdbc191aabebe80ef",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1ProjectionAdapter": "62b982def4ccd60f249b55eb986cf17386b173ec20781fc2bf80ef8b06267ed5",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1Support": "81bf417011436e25a871240a3234c534c35eabb94003559d8bc79de90b56b87c",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2MassData": "730661df540649a68f2cdd5cb0242086b5128de5caed107fe984f945a89ef8d2",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2MassWeightsRead": "52f44d1e6c2ea242d4440b7bb331b8a44858a5cf758764459a34732d8b881ce4",
    "SDIRK8CleanOpeningArchiveNearZeroQuadraticW0TapeInput": "94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
}
DEN, W, RAW, RADIX_BITS = 449821627807829572516,19,28,384
CAPS = {"input_file_bytes":65536,"input_total_bytes":262144,"output_total_bytes":32768,
        "scalar_products":7000,"packed_products":600,"exact_divisions":72,
        "scalar_bits":384,"packed_bits":10880}
AFFINE = ((0,-4),(-4,8),(4,-4),(12,-12),(-12,8),(8,-4))
WEIGHTS_SOURCE = ("|.strict=>quadraticW0C2StrictWeights|.mass=>quadraticW0C2MassWeights"
                  "|.clock=>quadraticW0C2ClockWeights")
CHECK_SOURCE = "quadraticW0C1ExactCheckbase(quadraticW0C0Weightscoord)rj"


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path,h):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=CAPS["input_file_bytes"],
         f"bad immutable source {path}")
    raw = path.read_bytes()
    need(len(raw)<=CAPS["input_file_bytes"] and sha(raw)==h,f"immutable pin differs {path}")
    return raw


def locked(repo):
    src = pin(repo/A_ENGINE,A_SHA)
    helper = pin(repo/B_ENGINE,B_SHA)
    raw_receipt = pin(repo/B_RECEIPT,B_RECEIPT_SHA)
    paid = json.loads(raw_receipt)
    need(paid["selector"]=="W0 doubled signed c2.b only" and paid["generator_sha256"]==B_SHA and
         paid["lean_sha256"]==PINS[NS+"W0C2MassData"] and paid["widths"]["weight"]==6,
         "wrong paid positive mass weight ancestry")
    A = {"__name__":"_rk_w0_u_mass_plain_j_engine","__file__":str(repo/A_ENGINE)}
    B = {"__name__":"_rk_w0_u_mass_low_helpers","__file__":str(repo/B_ENGINE)}
    exec(compile(src,str(repo/A_ENGINE),"exec"),A)
    exec(compile(helper,str(repo/B_ENGINE),"exec"),B)
    need(A["NS"]==B["NS"]==NS and A["PREFIX"]==B["PREFIX"]==PREFIX and
         A["DEN"]==B["DEN"]==DEN and A["INPUT_WIDTH"]==W and A["AFFINE"]==AFFINE and
         A["PAIRS"]==B["PAIRS"] and A["SHIFTS"]==B["SHIFT"] and not any(B["observed"].values()),
         "immutable helper schema differs")
    # No earlier main or helper constructor is invoked. The old namespaces
    # are fresh and private; mutate only their per-run width/cap dictionaries.
    A["RAW"] = RAW
    B.update({"CAPS":dict(CAPS),"RAW":RAW,"RADIX_BITS":RADIX_BITS,"BASE":1<<RADIX_BITS})
    return A,B,len(src)+len(helper)+len(raw_receipt)


def links(B,files):
    before = B["before"]
    j = before(files[NS+"R0JPacket"],"def quadraticC1AffineCoeffs : Fin 6→ℤ×ℤ :=",
               "def quadraticC1JExpr")
    need(j=="!["+",".join(f"({a},{b})" for a,b in AFFINE)+"]","literal affine right J changed")
    u = files[NS+"W0C0JProjection"]
    need(before(u,"def quadraticW0C0Weights : QuadraticC3Coordinate→Fin 6→Fin 2→ZP",
         "def quadraticW0C0WeightWidth")==WEIGHTS_SOURCE,"U positive weight mapping changed")
    need(before(u,"    (r : QuadraticTimeTapes) (j : Fin 4) : Bool :=",
         "theorem actual_quadratic_W0_c0_projection_of_exact")==CHECK_SOURCE,
         "plain positive U circuit checker changed")


def emit(B,tape):
    rows = B["fmt_vec"](B["fmt_list"](r) for r in tape)
    return f"""module

public import RKCert.ReviewedNative.{NS}W0C0JProjection

@[expose] public section

/-! Data only: positive mass coordinate of U, four exact
28-slot tapes. The checked C2 mass weights are not copied. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0C0MassBase : ℕ := {hex(B["BASE"])}

def quadraticW0C0MassTape : QuadraticTimeTapes :=
  {rows}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--selector",required=True,action="append",choices=("u-mass",))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(args.selector==["u-mass"],"one fixed positive U mass selector required")
    out = args.out
    need(args.repo.is_absolute() and args.repo.is_dir(),"absolute canonical repo required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink()
         and not os.path.lexists(out),"absolute isolated absent output required")
    A,B,count = locked(args.repo)
    need(len(PINS)==16,"wrong bound to exact Lean ingress")
    files = {}
    for k,h in PINS.items():
        raw = pin(args.repo/(PREFIX+k+".lean"),h)
        count += len(raw)
        need(count<=CAPS["input_total_bytes"],"aggregate input byte cap")
        files[k] = raw.decode("utf-8")
    links(B,files)
    weights = A["paid_weights"](B,files[NS+"W0C2MassData"],"C2Mass",6)
    p1 = B["original_tape"](files[NS+"JetLiteral"],files[NS+"W0TapeInput"])
    need(len(p1)==4 and all(len(x)==19 for x in p1),"bad exact original P1 width")
    tape = A["primary"](B,p1,weights)
    need(len(tape)==4 and all(len(x)==28 for x in tape),"non-exact plain target width")
    bounds = A["exact_compare"](B,p1,weights,tape)
    need((B["observed"]["scalar_products"],B["observed"]["packed_products"],
         B["observed"]["exact_divisions"])==(6363,434,72),"fixed operation count differs")
    data = emit(B,tape)
    leaf = NS+"W0C0MassData.lean"
    order = f"{sha(data)}  {PREFIX}{leaf}\n".encode("ascii")
    receipt = {"selector":"u-mass","scope":"one positive U.b plain coordinate only",
               "generator_sha256":sha(Path(__file__).read_bytes()),
               "input_pins":{PREFIX+k+".lean":h for k,h in PINS.items()},
               "helper_pins":{A_ENGINE:A_SHA,B_ENGINE:B_SHA,B_RECEIPT:B_RECEIPT_SHA},
               "input_total_bytes":count,"weight_source":"positive paid C2 mass weights verbatim",
               "outer_program_sign":1,"stock_column_sign":1,"normalization":"2*D*normalized column 0 .b",
               "denominator":DEN,"input_denominator_power":1,"clear_radical_factor":2,
               "widths":[19,6,28],"radix_exponent":RADIX_BITS,"strict_bound_bits":bounds,
               "carry_slots":0,"caps":CAPS,"observed":B["observed"],
               "lean_sha256":sha(data),"order_sha256":sha(order)}
    raw = (json.dumps(receipt,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(raw)+len(data)+len(order)<=CAPS["output_total_bytes"],"aggregate output cap")
    out.mkdir(exist_ok=False)
    for f,s in ((leaf,data),("ORDER.sha256",order),("receipt.json",raw)):
        with (out/f).open("xb") as dest:
            dest.write(s)
    print(json.dumps({"selector":"u-mass","observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(raw)},sort_keys=True))


if __name__ == "__main__":
    main()
