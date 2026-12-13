#!/usr/bin/env python3
"""Exactly one remaining fused bare W=0 r2 limb: 0, 3, or 2.

Only the selected signed bare expression is tested. Reuse the
approved limb-one loader, never its main, direct, or pack comparator.
No repeated limb one, target, outside scalar, H dot Q, or Lean.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
PAID = "ai-generated/research/sdirk8-w0-r2-bare-one/"
BANK = "ai-generated/research/sdirk8-w0-r2-factor-bank"
BANK_SEAL = PAID+"factor-seal.json"
BANK_SEAL_SHA = "7a803fb842af241cc5a65ffc35b643fd0e68091aeecc3eb1098212ad6c6a0889"
ONE_DRIVER = PAID+"exact-w0-r2-bare-one.py"
ONE_RECEIPT = PAID+"receipt.json"
ONE_ORDER = PAID+"ORDER.sha256"
ONE_DATA = PREFIX+NS+"W0R2BareOneData.lean"
ONE_CHECKED = PREFIX+NS+"W0R2BareOneChecked.lean"
ONE_SYMBOLIC = PREFIX+NS+"W0R2BareOne.lean"
TAIL_SYMBOLIC = PREFIX+NS+"W0R2BareTail.lean"
EXTRA = {
    ONE_DRIVER: "6414af3f7e935c0c233fee7a2b1de853bfe0dbd53aa10e87c9927c0d03553173",
    ONE_RECEIPT: "900e18807c44921ebc08734fe4461d8567c7f28f44925ef3a12ce767bdb63df9",
    ONE_ORDER: "bafb5ee6356f1b321add4a2343575a511ac335534dac933e25e0494d44790768",
    ONE_DATA: "11b97074893a930629194be0501a195438356c187694e96786af1bc10c7a9f1f",
    ONE_CHECKED: "3db2c035c1df140496309509aeb7a4082af67fd8d80ae89bae5c9987abea2fde",
    ONE_SYMBOLIC: "ccddada1c30ef6ea833925eba48ef1331635428e285333eef898c94fc2915af0",
    TAIL_SYMBOLIC: "2e7ccb83001ffda57bc0d759a7dfe99537834a0778fd279cc2ac2b8e53438614",
}
KEEP, RAW, RADIX = 29, 57, 1552
INPUT_FILE_CAP, INPUT_TOTAL_CAP, OUTPUT_TOTAL_CAP = 65536, 278528, 40960
SIGN = "A*Dflat-Gamma29*HPflat"
# Selector: j, label, scalar products, packed products, coefficient bits,
# combined L1 bits, packed register bits. Counts include both signed arms.
SELECT = {
    "w0-r2-bare-zero": (0,"Zero",7020,493,1528,1534,88446),
    "w0-r2-bare-three": (3,"Three",8464,495,1529,1535,88447),
    "w0-r2-bare-two": (2,"Two",9958,499,1531,1537,88449),
}
FLAT = {
    0: ((0,0,1),(1,3,-1),(2,2,-1),(3,1,-1),(3,3,-10)),
    3: ((0,3,1),(1,2,1),(2,1,1),(3,0,1),(2,3,10),(3,2,10)),
    2: ((0,2,1),(1,1,1),(2,0,1),(1,3,10),(2,2,10),(3,1,10),(3,3,99)),
}
FOLDS = {0:((0,1),(4,-1),(6,-10)), 3:((3,1),(5,10)), 2:((2,1),(4,10),(6,99))}


def need(ok,why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path,h):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=INPUT_FILE_CAP,
         f"bad immutable extra input {path}")
    raw = path.read_bytes()
    need(len(raw)<=INPUT_FILE_CAP and sha(raw)==h, f"pin mismatch {path}")
    return raw


def linked(B,extra):
    before = B["before"]
    t = extra[TAIL_SYMBOLIC].decode("utf-8")
    o = extra[ONE_SYMBOLIC].decode("utf-8")
    expr = before(t,"def quadraticW0R2BareLimbExpr (j : Fin 4) : Expr :=",
                  "theorem quadratic_w0_r2_bare_limb_one_eq")
    need(expr==".minus(quadraticTapeProductExprquadraticW0R2AffineLiteralquadraticW0R2BareDj)"
         "(quadraticTapeProductExprquadraticW0R2Guard29LiteralquadraticW0R2BareHPj)" and
         before(o,"def quadraticW0R2BareOneExpr : Expr :=","theorem quadratic_w0_r2_bare_one_factor_expr")==
         ".minus(quadraticTapeProductExprquadraticW0R2AffineLiteralquadraticW0R2BareD1)"
         "(quadraticTapeProductExprquadraticW0R2Guard29LiteralquadraticW0R2BareHP1)",
         "wrong paid factor order or signed two-arm expression")
    need(before(t,"def quadraticW0R2BareTailLimbCheck (j : Fin 4) (base : ℕ) (rem high : ZP) : Bool :=",
                "theorem quadratic_w0_r2_bare_tail_limb_read")==
         "equalCheckbase(quadraticW0R2BareLimbExprj)(.plus(.atomrem)(.times(.atom(shift[1]29))(.atomhigh)))",
         "wrong short carry syntax")


def locked(repo,caps):
    extra = {k:pin(repo/k,h) for k,h in EXTRA.items()}
    H = {"__name__":"_rk_w0_r2_bare_tail_paid_loader_only","__file__":str(repo/ONE_DRIVER)}
    exec(compile(extra[ONE_DRIVER],str(repo/ONE_DRIVER),"exec"),H)
    need(H["NS"]==NS and H["PREFIX"]==PREFIX and H["SIGN"]==SIGN and
         (H["KEEP"],H["RAW"],H["RADIX"])==(KEEP,RAW,RADIX) and
         H["FLAT"]==((0,1,1),(1,0,1),(2,3,-1),(3,2,-1)),
         "immutable first-bare loader schema")
    B,f,bd,count,manifest = H["locked"](repo,repo/BANK,repo/BANK_SEAL,BANK_SEAL_SHA)
    fixed = {PREFIX+k+".lean":h for k,h in H["PINS"].items()}
    helpers = {H["HELPER"]:H["HELPER_SHA"],H["HELPER_RECEIPT"]:H["HELPER_RECEIPT_SHA"]}
    need(len(fixed)==24 and len(helpers)==2 and not (set(fixed)|set(helpers))&set(EXTRA)
         and not any(B["observed"].values()),"unexpected pinned input schema or nonzero initial counter")
    rec = json.loads(extra[ONE_RECEIPT],object_pairs_hook=H["unique"])
    need(rec["selector"]=="w0-r2-bare-one" and rec["generator_sha256"]==EXTRA[ONE_DRIVER] and
         rec["lean_sha256"]==EXTRA[ONE_DATA] and rec["order_sha256"]==EXTRA[ONE_ORDER] and
         extra[ONE_ORDER]==f"{EXTRA[ONE_DATA]}  {ONE_DATA}\n".encode("ascii") and
         rec["canonical_input_pins"]==fixed and rec["helper_pins"]==helpers and
         rec["stock_factor_bank_pins"]==manifest and rec["factor_builder_sha256"]==H["BANK_BUILDER_SHA"] and
         rec["input_total_bytes"]==count==208560 and
         rec["signed_expression"]==SIGN and rec["radical_limb"]==1 and rec["raw_radical_fold"]==[[1,1],[5,-1]] and
         rec["input_widths"]=={"A":19,"Dflat":29,"Gamma29":29,"HPflat":29} and
         rec["prefix_D0_HP"]==3 and rec["split"]==[29,28] and rec["radix_exponent"]==1552 and
         rec["external_scale_multiplies"]==0 and rec["strict_bound_bits"]==1473 and
         rec["observed"]=={"exact_divisions":0,"packed_bits":88384,"packed_products":489,
                           "scalar_bits":1473,"scalar_products":5576},
         "paid bare limb-one receipt ancestry")
    linked(B,extra)
    a,d,g,h = H["tapes"](B,f,bd)
    B.update({"CAPS":dict(caps),"RAW":RAW,"RADIX_BITS":RADIX,"BASE":1<<RADIX})
    count += sum(map(len,extra.values()))
    need(len(extra)==7 and count<=INPUT_TOTAL_CAP,"aggregate tail input byte cap")
    return B,(a,d,g,h),count,fixed,helpers,manifest


def primary(B,j,a,d,g,h):
    mul,guard = B["mul"],B["guard"]
    out = [0]*RAW
    for s,p,q in ((1,a,d),(-1,g,h)):
        for k,l,w in FLAT[j]:
            src = p[k] if abs(w)==1 else [mul(w,x) for x in p[k]]
            for i,x in enumerate(src):
                for e,y in enumerate(q[l]):
                    v = mul(x,y)
                    if w==-1:
                        v = -v
                    out[i+e] = guard(out[i+e]+(v if s==1 else -v))
    return out[:KEEP],out[KEEP:]


def independently_pack(B,j,a,d,g,h,rem,high,norm_bits):
    mul,guard,total,norm = (B[k] for k in ("mul","guard","total","norm"))
    pa,pd,pg,ph = ([B["pack"](row) for row in p] for p in (a,d,g,h))

    def raw(p,q,n):
        return total((mul(p[k],q[n-k],True) for k in range(4) if 0<=n-k<4),True)

    def limb(p,q):
        terms = []
        for n,w in FOLDS[j]:
            term = raw(p,q,n)
            # Exactly one signed multiplier per non-unit raw group, not per leaf pair.
            terms.append(term if w==1 else -term if w==-1 else mul(w,term,True))
        return total(terms,True)

    expr = guard(limb(pa,pd)-limb(pg,ph),True)
    split = total((B["pack"](rem),B["packshift"](B["pack"](high),KEEP)),True)
    need(expr==split,"independent grouped signed bare-tail comparison")
    n_a,n_d,n_g,n_h = ([norm(row) for row in p] for p in (a,d,g,h))

    def leaf_norm(x,y,w):
        v = mul(x,y)
        return v if abs(w)==1 else mul(abs(w),v)

    syn = total(leaf_norm(p[k],q[l],w) for p,q in ((n_a,n_d),(n_g,n_h)) for k,l,w in FLAT[j])
    bound = total((syn,norm(rem),norm(high)))
    need(bound.bit_length()<=norm_bits and bound<B["BASE"],"source plus split strict L1/radix cap")
    return bound.bit_length()


def emit(B,label,j,rem,high):
    return f"""module

public import RKCert.ReviewedNative.{NS}W0R2BareTail

@[expose] public section

/-! Data only: signed bare r2 limb {j}, 29 retained and 28 high.
No target fit, other limb, or Lean comparison asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R2Bare{label}Base : ℕ := {hex(B["BASE"])}

def quadraticW0R2Bare{label}Remainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R2Bare{label}Carry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--selector",required=True,action="append",choices=tuple(SELECT))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(len(args.selector)==1,"only one separately reviewed bare-tail selector")
    selector, = args.selector
    j,label,scalar,packed,coef_bits,norm_bits,pack_bits = SELECT[selector]
    flat = FLAT[j]
    groups = FOLDS[j]
    need(sorted(flat)==sorted((k,n-k,w) for n,w in groups for k in range(4) if 0<=n-k<4),
         "flat and grouped signed stencils differ")
    n = len(flat)
    wf = sum(abs(w)!=1 for _,_,w in flat)
    wg = sum(abs(w)!=1 for _,w in groups)
    # Structural counter preflight only; do not count one multiplication
    # per weighted flat pair in the packed path.
    expected_scalar = n*(19*29+29*29)+(19+29)*wf+2*(n+wf)
    expected_packed = 4*(19+29+29+29)+57+2*(n+wg)
    need((scalar,packed)==(expected_scalar,expected_packed),"declared counter formula mismatch")
    repo,out = args.repo,args.out
    need(repo.is_absolute() and repo.is_dir() and not repo.is_symlink(),"absolute canonical repo")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and
         not os.path.lexists(out) and repo not in out.parents,"isolated absent output")
    caps = {"input_file_bytes":INPUT_FILE_CAP,"input_total_bytes":INPUT_TOTAL_CAP,
            "output_total_bytes":OUTPUT_TOTAL_CAP,"scalar_products":scalar,"packed_products":packed,
            "exact_divisions":0,"scalar_bits":norm_bits,"packed_bits":pack_bits}
    B,operands,count,fixed,helpers,manifest = locked(repo,caps)
    rem,high = primary(B,j,*operands)
    need((len(rem),len(high))==(29,28) and all(abs(v).bit_length()<=coef_bits for v in rem+high),
         "padded short split or coefficient magnitude")
    bound = independently_pack(B,j,*operands,rem,high,norm_bits)
    need(tuple(B["observed"][k] for k in ("scalar_products","packed_products","exact_divisions"))==
         (scalar,packed,0),"actual selected operation counts")
    data = emit(B,label,j,rem,high)
    leaf = NS+"W0R2Bare"+label+"Data.lean"
    order = f"{sha(data)}  {PREFIX}{leaf}\n".encode("ascii")
    rec = {"selector":selector,"scope":"one remaining bare r2 limb only",
           "generator_sha256":sha(Path(__file__).read_bytes()),"input_total_bytes":count,
           "extra_input_pins":EXTRA,"canonical_input_pins":fixed,"helper_pins":helpers,
           "stock_factor_bank_pins":manifest,"bank_manifest_path":BANK_SEAL,
           "signed_expression":SIGN,"radical_limb":j,"raw_radical_fold":groups,
           "input_widths":{"A":19,"Dflat":29,"Gamma29":29,"HPflat":29},"prefix_D0_HP":3,
           "radix_exponent":RADIX,"split":[29,28],"external_scale_multiplies":0,
           "input_coefficient_bits":[290,1176,698,820],"output_coefficient_bit_cap":coef_bits,
           "strict_bound_bits":bound,"caps":caps,"observed":B["observed"],
           "lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt = (json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt)<=OUTPUT_TOTAL_CAP,"output byte cap")
    out.mkdir(exist_ok=False)
    for name,raw in ((leaf,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as stream:
            stream.write(raw)
    print(json.dumps({"selector":selector,"observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__=="__main__":
    main()
