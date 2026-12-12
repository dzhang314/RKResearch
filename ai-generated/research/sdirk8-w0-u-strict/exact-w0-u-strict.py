#!/usr/bin/env python3
"""Single positive U.a of the literal W=0 chart.

Use only the paid C2 strict weights and the literal scaled P1 tap.
The signed C3/c1a weights, old main routines, and old powers are not
used. Output four plain 29-slot tapes, with no carry or H evaluation.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
OLD = "ai-generated/research/sdirk8-w0-u-mass/"
ENGINE = OLD+"exact-w0-u-mass.py"
ENGINE_SHA = "f0ea8895848708ea17a5f90813f8226e68dd47c6c82e34afa2a2bd793c5c4e10"
ENGINE_RECEIPT = OLD+"receipt.json"
ENGINE_RECEIPT_SHA = "23c86738778ec65efd39415c3006546c28bb96bb8af539c654b17ad23f14ce02"
OLD_DATA_SHA = "00c4f5f18b36f0c6c31186833e89a22a3846f52d4756e610e29272cfc6274820"
REPLACE = (NS+"W0C2MassData",NS+"W0C2MassWeightsRead",NS+"R0MassPolarBank")
EXTRA = {
    NS+"W0C2StrictData":"317038d682889560221a603745e08372e4bae348fc01376f66af4d8d60b7e19d",
    NS+"W0C2StrictWeightsRead":"52e8b391499403093bc917253472b0cb8d433224c5bed1adef691cdc922a1f93",
    NS+"W0C0MassChecked":"2b0e3f34b2b80480c2b3db754d5347649357445d64dcda794166282da873ac5a",
    NS+"W0C0ClockChecked":"23389a2bfaa3c081ffbb439064fecb29c56ba34a3721ac2c8d37b86d024152d1",
    NS+"W0R12HACrossActual":"15979c8be276e8f488d09921f71bb73836cb37a4889be067c0a3ce78aacfdd50",
}
DEN, INPUT, WEIGHT, RAW, RADIX = 449821627807829572516, 19, 7, 29, 384
CAPS = {"input_file_bytes":65536,"input_total_bytes":262144,"output_total_bytes":32768,
        "scalar_products":8000,"packed_products":600,"exact_divisions":72,
        "scalar_bits":384,"packed_bits":11264}


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path, digest):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=CAPS["input_file_bytes"],
         f"bad immutable input {path}")
    raw = path.read_bytes()
    need(len(raw)<=CAPS["input_file_bytes"] and sha(raw)==digest, f"immutable pin differs {path}")
    return raw


def locked(repo):
    raw = pin(repo/ENGINE,ENGINE_SHA)
    prev = pin(repo/ENGINE_RECEIPT,ENGINE_RECEIPT_SHA)
    rec = json.loads(prev)
    M = {"__name__":"_rk_w0_u_strict_mass_library_only","__file__":str(repo/ENGINE)}
    exec(compile(raw,str(repo/ENGINE),"exec"),M)
    need((M["NS"],M["PREFIX"],M["DEN"],M["W"],M["RAW"],M["RADIX_BITS"]) ==
         (NS,PREFIX,DEN,INPUT,28,RADIX) and len(M["PINS"])==16 and
         rec["selector"]=="u-mass" and rec["generator_sha256"]==ENGINE_SHA and
         rec["lean_sha256"]==OLD_DATA_SHA and rec["widths"]==[19,6,28] and
         rec["input_pins"]=={PREFIX+k+".lean":h for k,h in M["PINS"].items()} and
         rec["helper_pins"]=={M["A_ENGINE"]:M["A_SHA"],M["B_ENGINE"]:M["B_SHA"],
                              M["B_RECEIPT"]:M["B_RECEIPT_SHA"]},
         "mass loader ancestry mismatch")
    # M.locked merely pins and loads the original two helper sources.
    # Neither earlier main, numerical data check nor old power path runs.
    A,B,helpers_bytes = M["locked"](repo)
    need(not any(B["observed"].values()) and A["INPUT_WIDTH"]==INPUT,
         "earlier arithmetic or width mismatch")
    need(set(REPLACE)<=M["PINS"].keys() and not EXTRA.keys()&M["PINS"].keys(),
         "strict replacement set mismatch")
    pins = {**{k:h for k,h in M["PINS"].items() if k not in REPLACE},**EXTRA}
    need(len(pins)==18, "wrong exact strict Lean pin count")
    count = helpers_bytes+len(raw)+len(prev)
    files = {}
    for k,h in pins.items():
        data = pin(repo/(PREFIX+k+".lean"),h)
        count += len(data)
        need(count<=CAPS["input_total_bytes"],"aggregate ingress cap")
        files[k] = data.decode("utf-8")
    M["links"](B,files)
    A["RAW"] = RAW
    B.update({"RAW":RAW,"CAPS":dict(CAPS)})
    return M,A,B,pins,files,count


def strict_links(B,f):
    before = B["before"]
    stock = f[NS+"R0StrictBank"]
    strict = before(stock,"def quadraticR0StrictMatrix (g : R) : Kernels R :=",
                    "theorem quadratic_r0_strict_word_basis")
    left = before(stock,"def quadraticW0LeftJ (g a : R) : Kernels R :=",
                  "theorem quadratic_r0_left_J")
    positive = before(f[NS+"W0C2StrictWeightsRead"],
                      "theorem quadratic_w0_c2_strict_weight_read (g a : R) (i : Fin 6) :",
                      " := by")
    need(strict=="funij=>(mass(i.val+j.val+2):R)-g*(mass(i.val+j.val+1):R)" and
         left=="quadraticSkew(g^4*(-4-4*a))(g^3*(4+8*a))(g^2*(-4*a))"
               "(g^2*(-12*a))(g*(-4+8*a))(4-4*a)" and
         positive=="quadraticR0PairWeight(quadraticR0StrictMatrixg)(quadraticW0LeftJga)"
                   "(quadraticC2Pairi).1(quadraticC2Pairi).2="
                   "IntegerPolyRootReplay.eval(quadraticW0C2StrictWeightsi0)g+"
                   "a*IntegerPolyRootReplay.eval(quadraticW0C2StrictWeightsi1)g",
         "stock strict moment or positive left-J orientation changed")
    need(before(f[NS+"W0C0JProjection"],
                "def quadraticW0C0WeightWidth : QuadraticC3Coordinate→ℕ",
                "def quadraticW0C0LeftWeight")=="|.strict=>7|.mass=>6|.clock=>6",
         "strict weight support changed")


def emit(B,tape):
    rows = B["fmt_vec"](B["fmt_list"](r) for r in tape)
    return f"""module

public import RKCert.ReviewedNative.{NS}W0C0JProjection

@[expose] public section

/-! Data only: positive strict coordinate of U, four exact
29-slot tapes. The checked C2 strict weights are not copied. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0C0StrictBase : ℕ := {hex(B["BASE"])}

def quadraticW0C0StrictTape : QuadraticTimeTapes :=
  {rows}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--selector",required=True,action="append",choices=("u-strict",))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(args.selector==["u-strict"],"one fixed positive strict selector")
    need(args.repo.is_absolute() and args.repo.is_dir() and not args.repo.is_symlink(),
         "absolute canonical repo required")
    out = args.out
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink()
         and not os.path.lexists(out),"isolated absent output required")
    M,A,B,pins,f,count = locked(args.repo)
    strict_links(B,f)
    w = A["paid_weights"](B,f[NS+"W0C2StrictData"],"C2Strict",WEIGHT)
    p1 = B["original_tape"](f[NS+"JetLiteral"],f[NS+"W0TapeInput"])
    need(len(p1)==4 and all(len(x)==INPUT for x in p1),"wrong original P1 width")
    tape = A["primary"](B,p1,w)
    need(len(tape)==4 and all(len(x)==RAW for x in tape),"strict plain target width differs")
    bounds = A["exact_compare"](B,p1,w,tape)
    need((B["observed"]["scalar_products"],B["observed"]["packed_products"],
         B["observed"]["exact_divisions"])==(7275,450,72),"fixed operation count differs")
    data = emit(B,tape)
    leaf = NS+"W0C0StrictData.lean"
    order = f"{sha(data)}  {PREFIX}{leaf}\n".encode("ascii")
    rec = {"selector":"u-strict","scope":"one positive U.a plain coordinate only",
           "generator_sha256":sha(Path(__file__).read_bytes()),
           "input_pins":{PREFIX+k+".lean":h for k,h in pins.items()},
           "helper_pins":{ENGINE:ENGINE_SHA,ENGINE_RECEIPT:ENGINE_RECEIPT_SHA,
                          M["A_ENGINE"]:M["A_SHA"],M["B_ENGINE"]:M["B_SHA"],
                          M["B_RECEIPT"]:M["B_RECEIPT_SHA"]},
           "input_total_bytes":count,"weight_source":"positive checked C2 strict weights verbatim",
           "stored_weight_sign":1,"outer_program_sign":1,"stock_column_sign":1,
           "normalization":"2*D*normalized column 0 .a","denominator":DEN,
           "input_denominator_power":1,"clear_radical_factor":2,
           "widths":[INPUT,WEIGHT,RAW],"radix_exponent":RADIX,
           "strict_bound_bits":bounds,"carry_slots":0,"caps":CAPS,"observed":B["observed"],
           "lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt = (json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(receipt)+len(order)<=CAPS["output_total_bytes"],"output byte cap")
    out.mkdir(exist_ok=False)
    for name,blob in ((leaf,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as dest:
            dest.write(blob)
    print(json.dumps({"selector":"u-strict","observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__ == "__main__":
    main()
