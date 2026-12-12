#!/usr/bin/env python3
"""Fixed signed H.a radical limb 0 of the peeled W=0 chart.

Reuse only the pinned H.a limb-1 loader and the four paid U/R inputs;
never replay limb 1 or its previous main. Keep time width 32, exact
high tape 27. No other limb, H coordinate, dot product or target.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
INGRESS = NS+"W0R12HCrossOne"
LEAF = NS+"W0R12HCrossZeroData.lean"
OLD = "ai-generated/research/sdirk8-w0-h-a-one/"
LOADER = OLD+"exact-w0-h-a-one.py"
LOADER_SHA = "591980841dd16964009d4c4740de63d6de0dbd2a021d5c4a1e3d396e20c13235"
ONE_RECEIPT = OLD+"receipt.json"
ONE_RECEIPT_SHA = "5734ef7cc34e3a4463ddcc043345cf6c1f39a1b58a118f2e8825c3f9d9cfbdbf"
ONE_ORDER = OLD+"ORDER.sha256"
ONE_ORDER_SHA = "8d31f75ee88ef70d2e227da43d37b0428f694e41b21994d5a82fcf4eef745f74"
ONE_DATA = PREFIX+INGRESS+"Data.lean"
ONE_DATA_SHA = "0c53ed02f8bd8da6924117926cfad6c3a6fb3e0f4a6b5aa84fe9aeb3d9dac188"
ONE_CHECKED = PREFIX+INGRESS+"Checked.lean"
ONE_CHECKED_SHA = "4d9117070fd6c79d94457007eaae7450ccbe4a5e97b3b48d7cf4a7026a1ab7f5"
INGRESS_SHA = "dc43fb2222ea8d476545eab6d012089a078f4a4864e67b4b7028a015ad72bb63"
EXTRA = {LOADER:LOADER_SHA, ONE_RECEIPT:ONE_RECEIPT_SHA, ONE_ORDER:ONE_ORDER_SHA,
         ONE_DATA:ONE_DATA_SHA, ONE_CHECKED:ONE_CHECKED_SHA}
N, RAW, RADIX_BITS = 32, 59, 1024
CAPS = {
    "input_file_bytes":32768, "input_total_bytes":163840, "output_total_bytes":24576,
    "scalar_products":9028, "packed_products":551, "exact_divisions":0,
    "scalar_bits":1009, "packed_bits":60416,
}
TERMS = ((0,0,1),(1,3,-1),(2,2,-1),(3,1,-1),(3,3,-10))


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


def reuse(repo):
    extra = {k:pin(repo/k,h) for k,h in EXTRA.items()}
    prev = json.loads(extra[ONE_RECEIPT])
    need((prev["selector"],prev["radical_limb"],prev["signed_expression"]) ==
         ("h-a-one",1,"U.b*R.c - U.c*R.b") and
         prev["time_widths"] == [28,32,28,32,59,32,27] and
         prev["raw_radical_fold"] == [[1,1],[5,-1]] and
         (prev["generator_sha256"],prev["lean_sha256"],prev["order_sha256"]) ==
         (LOADER_SHA,ONE_DATA_SHA,ONE_ORDER_SHA) and
         extra[ONE_ORDER] == f"{ONE_DATA_SHA}  {ONE_DATA}\n".encode("ascii") and
         prev["external_scale_multiplies"] == 0, "wrong checked H.a limb-1 ancestry")
    H = {"__name__":"_rk_h_a_zero_one_tape_loader_only","__file__":str(repo/LOADER)}
    exec(compile(extra[LOADER],str(repo/LOADER),"exec"),H)
    need((H["NS"],H["PREFIX"],H["INGRESS"],H["N"],H["RAW"],H["RADIX_BITS"]) ==
         (NS,PREFIX,INGRESS,N,RAW,RADIX_BITS) and H["PINS"][INGRESS] == INGRESS_SHA,
         "prior loader shape")
    # Recheck the fifteen original Lean pins plus both packing-helper
    # pins. In the old file, this only validates the fixed input bytes.
    B,f,prior_bytes = H["load_inputs"](repo)
    pins = {PREFIX+k+".lean":h for k,h in H["PINS"].items()}
    old_helpers = {H["ENGINE"]:H["ENGINE_SHA"], H["ENGINE_RECEIPT"]:H["ENGINE_RECEIPT_SHA"]}
    need(prev["input_pins"] == pins and prev["helper_pins"] == old_helpers and
         prev["input_total_bytes"] == prior_bytes and not any(B["observed"].values()),
         "prior loader inputs changed")
    all_pins = {**pins,**old_helpers,**EXTRA}
    input_bytes = prior_bytes+sum(len(raw) for raw in extra.values())
    need(len(all_pins) == 22 and input_bytes <= CAPS["input_total_bytes"], "total input cap")
    B["CAPS"] = dict(CAPS)

    a,b = H["left"](B,f,"Mass",259), H["right"](B,f,"Clock",734)
    c,d = H["left"](B,f,"Clock",258), H["right"](B,f,"Mass",735)
    need(all(len(p) == 4 and all(len(row) == w for row in p)
             for p,w in ((a,28),(b,32),(c,28),(d,32))), "wrong fixed time window")
    return B,(a,b,c,d),all_pins,input_bytes


def flattened_convolution(B,a,b,c,d):
    mul,guard = B["mul"],B["guard"]
    raw = [0]*RAW
    for outer,p,q in ((1,a,b),(-1,c,d)):
        for i,j,w in TERMS:
            k = abs(w)
            # Pay one preweight per left coefficient only when k>1.
            left = p[i] if k == 1 else [mul(k,x) for x in p[i]]
            positive = (outer > 0) == (w > 0)
            for e,x in enumerate(left):
                for f,y in enumerate(q[j]):
                    xy = mul(x,y)
                    raw[e+f] = guard(raw[e+f]+(xy if positive else -xy))
    need(all(abs(x).bit_length() <= 1003 for x in raw), "signed H.a limb-0 bit cap")
    rem,high = raw[:N],raw[N:]
    need((len(rem),len(high)) == (32,27), "32+27 split")
    return rem,high


def independently_packed(B,a,b,c,d,rem,high):
    mul,total,guard,norm,pack = (B[k] for k in ("mul","total","guard","norm","pack"))
    A,C,D,E = [[pack(row) for row in p] for p in (a,b,c,d)]

    def read_constant(p,q):
        # Independent grouping of raw radical degrees 0, 4, and 6.
        r0 = mul(p[0],q[0],True)
        r4 = total((mul(p[i],q[4-i],True) for i in (1,2,3)),True)
        r6 = mul(p[3],q[3],True)
        # z^4 = 10z^2-1 and z^6 = 99z^2-10.
        return total((r0,-r4,-mul(10,r6,True)),True)

    lhs = guard(read_constant(A,C)-read_constant(D,E),True)
    rhs = total((pack(rem),B["packshift"](pack(high),N)),True)
    need(lhs == rhs, "independent signed limb-zero carry mismatch")
    na,nb,nc,nd = [[norm(row) for row in p] for p in (a,b,c,d)]

    def syntax_terms(p,q):
        for i,j,w in TERMS:
            z = mul(p[i],q[j])
            yield z if abs(w) == 1 else mul(abs(w),z)

    bound = total((total(syntax_terms(na,nb)),total(syntax_terms(nc,nd)),norm(rem),norm(high)))
    need(bound < B["BASE"] and bound.bit_length() <= 1009, "signed syntax norm/radix cap")
    return bound.bit_length()


def emit(B,rem,high):
    return f"""module

public import RKCert.ReviewedNative.{INGRESS}

@[expose] public section

/-! Data only: H.a radical limb 0, with 32 retained and 27 high
time coefficients. No comparison asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R12HAZeroBase : ℕ := {hex(B["BASE"])}

def quadraticW0R12HAZeroRemainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R12HAZeroCarry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--selector",required=True,action="append",choices=("h-a-zero",))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(args.selector == ["h-a-zero"], "one fixed H.a limb-zero selector")
    need(args.repo.is_absolute() and args.repo.is_dir() and not args.repo.is_symlink(),
         "canonical absolute repo required")
    out = args.out
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink()
         and not os.path.lexists(out), "isolated absent output required")

    B,tapes,pins,input_bytes = reuse(args.repo)
    rem,high = flattened_convolution(B,*tapes)
    bound = independently_packed(B,*tapes,rem,high)
    need(tuple(B["observed"][k] for k in ("scalar_products","packed_products","exact_divisions")) ==
         (9028,551,0), "fixed H.a limb-zero operation counts")

    data = emit(B,rem,high)
    order = f"{sha(data)}  {PREFIX}{LEAF}\n".encode("ascii")
    rec = {"selector":"h-a-zero", "scope":"H.a radical limb 0 only; no Lean, other limb, dot or target",
           "generator_sha256":sha(Path(__file__).read_bytes()), "input_pins":pins,
           "input_total_bytes":input_bytes, "prior_stock_check_sha256":ONE_CHECKED_SHA,
           "signed_expression":"U.b*R.c - U.c*R.b", "radical_limb":0,
           "raw_radical_fold":[[0,1],[4,-1],[6,-10]], "radix_exponent":RADIX_BITS,
           "time_widths":[28,32,28,32,59,32,27], "output_coefficient_bit_cap":1003,
           "strict_bound_bits":bound, "U_scale":"2*D", "R_scale":"2*D^6",
           "external_scale_multiplies":0, "caps":CAPS,"observed":B["observed"],
           "lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt = (json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt) <= CAPS["output_total_bytes"], "output byte cap")
    out.mkdir(exist_ok=False)
    for name,raw in ((LEAF,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as f:
            f.write(raw)
    print(json.dumps({"selector":"h-a-zero","observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__ == "__main__":
    main()
