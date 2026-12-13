#!/usr/bin/env python3
"""One W=0 r2 bare radical limb 1. Only A*Dflat-Gamma29*HPflat."""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
SEL = "w0-r2-bare-one"
LEAF = NS+"W0R2BareOneData.lean"
BANK_LEAF = NS+"W0R2FactorBankData.lean"
BANK_STOCK = NS+"W0R2FactorBankChecked.lean"
BANK_SELECTOR = "w0-r2-linear-factor-bank"
BANK_BUILDER_SHA = "e963acec09539baec9c272c31a0955c5fa6b104b32564bef08dd862cb89415bc"
BANK_MANIFEST = "sdirk8-w0-r2-factor-bank-stock-seal-v1"
HELPER = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py"
HELPER_SHA = "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9"
HELPER_RECEIPT = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/receipt.json"
HELPER_RECEIPT_SHA = "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4"
PINS = {
    NS+"W0R2TapePrefix": "b4a73c683290e593ccaf9dc872d6eddb4f7f09287b67f943d89f16bdcb9b7955",
    NS+"W0R0DotChecked": "cafdbdc82ef9d6d1243c8b051f59e150338b6ff47120f2567bb571078c6d4f33",
    NS+"W0R0DotTailAssembly": "3a10a6d4010ec5ee44e21aa72c353df076c5a324b7603be53c5c69efc0428198",
    NS+"W0R12HPDotChecked": "0f50b403e5dd3bd3f4162f5bbbd0ecd73bd96d38e10fbe080422d9a435c4cdef",
    NS+"W0R12HPDotActual": "7fee8d167f42df4db783749c66826a2ac5f06a9f77b86528aaf2a1172245354b",
    NS+"TimeCarry": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    NS+"W0R0DotZeroData": "26a002b9ad62920a613f5dff7611e94eb454f5d9aa4e434b22c5f1ee8b801a9a",
    NS+"W0R0DotZeroChecked": "46b38beee2f4a9fc49d9a7769a0a87b92d3174aa2fd9ad21e7ab06092f0faca5",
    NS+"W0R12HPDotZeroData": "f2201b938727eb1f61db3c5d5ee9f2a2c0f14cebb63fafdfadc83af19ac4d63f",
    NS+"W0R12HPDotZeroChecked": "f84d4e50adda75072d7e20f5604fddd2465633bd28aa1112a04fe70c28f03e7d",
    NS+"W0R0DotOneData": "3ff2a7d1b477ff9b0d54091d9bea7e87b95ef91b662cbadcea4feafd6047a32e",
    NS+"W0R0DotOneChecked": "be50ef7694753d4294e6eaf6434917fa4da30e13c062940f6614e168567f432d",
    NS+"W0R12HPDotOneData": "2b8301a30ae7361e004ee7e426cce498927ad0af1fd2f6995db3bb76ff7ff47e",
    NS+"W0R12HPDotOneChecked": "516183bd251500b0a07770744dd4dfdf9bee5b240fcb1898f9197f8ff3a76db7",
    NS+"W0R0DotTwoData": "e12b0e19e94ca0a8b9b1f49b71993ee18a174aff9b6ae35a19ec02274cbd4978",
    NS+"W0R0DotTwoChecked": "2104d15ef3b0e9d5e5f505e9282e7ee7f4ab74b648430c02a6400adb4dc1aee8",
    NS+"W0R12HPDotTwoData": "f52479a5eb65bff8f84c2ee1e62a1e3cd28d2e3fc30e4ad798f261e3024671f1",
    NS+"W0R12HPDotTwoChecked": "1b2911115aaca62d67182e85cf2400084913b6382e4be68672fcac94cef7f756",
    NS+"W0R0DotThreeData": "a39f99c0f3858c8537fb5e14e443855bbf62c3ee4f5b2482510ec11a30913eb7",
    NS+"W0R0DotThreeChecked": "955e06bd52a0eb3ed64f90fedb505b51f40008be7d67e3c7b3b16594c86ab6da",
    NS+"W0R12HPDotThreeData": "52a3e03c52dec52575ca5f1930a58a7f2d4e0fe7e0483e0a54783ae9d8c5ea4b",
    NS+"W0R12HPDotThreeChecked": "2052e269b7d51306577de2782c8ab0ab730a438ed61c021d37681545d12d88f6",
    "IntegerPackedExprEquality": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "IntegerPolyPacking": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
}
BANK_INPUTS = {
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2FactorTapes.lean": "41a3c9895ed627aa8dad7125260a3c3188a528f93812467708a80ab34d63415c",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0PaidBank.lean": "56ea9243a3a9735f791fa67da6b50f77cc105e4bc7ba4684d360d9265b5e243e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0TapeInput.lean": "94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticJetLiteral.lean": "90f0382645f74390804ad3a45af35cfb3809493e68dbc3db3817ad6f33d1578e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Cube.lean": "57a0aba3039ac37bb498cd180dc682f83534075b00ca0e8eeb7d27fff18c812b",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power4.lean": "68927236590d83503b5d31523800c210d6bda96444da7472423fe2a09bbdc8cd",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power5.lean": "3e7641675adb43e7c0de73929c2e21f269cc24d181bc9fcb985a41e5050ffaa2",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power6.lean": "35fe21de17849896179610a7c3d00ced1b311b7c0f205cde74c3a30fd1640f22",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticSharedExteriorPowers.lean": "5d870a8f3b73908c57993503d1e7a93b72bc5f8a852517329ec2a8d86ffc914f",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py": "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/receipt.json": "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4",
}
LABELS = ("Zero","One","Two","Three")
KEEP, RAW, RADIX = 29, 57, 1552
CAPS = {"input_file_bytes":65536,"input_total_bytes":262144,"output_total_bytes":40960,
        "scalar_products":5576,"packed_products":489,"exact_divisions":0,
        "scalar_bits":1532,"packed_bits":88444}
SIGN = "A*Dflat-Gamma29*HPflat"
FLAT = ((0,1,1),(1,0,1),(2,3,-1),(3,2,-1))
FOLD_TEXT = ("letc:=quadraticRawTapeProductpq"
             "![.minus(.minus(c0)(c4))(.coeff10(c6)),.minus(c1)(c5),"
             ".plus(.plus(c2)(.coeff10(c4)))(.coeff99(c6)),.plus(c3)(.coeff10(c5))]")


def need(ok,why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def is_sha(h):
    return isinstance(h,str) and re.fullmatch(r"[0-9a-f]{64}",h) is not None


def pin(path,h,cap=CAPS["input_file_bytes"]):
    need(is_sha(h) and path.is_file() and not path.is_symlink() and path.stat().st_size<=cap,
         f"bad fixed input {path}")
    raw = path.read_bytes()
    need(len(raw)<=cap and sha(raw)==h, f"pin mismatch {path}")
    return raw


def unique(pairs):
    out = {}
    for k,v in pairs:
        need(k not in out,"duplicate JSON key in sealed artifact")
        out[k] = v
    return out


def locked_bank(repo,bank_dir,seal,seal_sha):
    sealraw = pin(seal,seal_sha,4096)
    s = json.loads(sealraw,object_pairs_hook=unique)
    need(set(s)=={"schema","builder","pins"} and s["schema"]==BANK_MANIFEST and
         s["builder"]==BANK_BUILDER_SHA,"bank seal provenance")
    roles = ("data","order","receipt","stock")
    need(isinstance(s["pins"],dict) and set(s["pins"])==set(roles) and
         all(is_sha(s["pins"][k]) for k in roles),"require exact four separately reviewed bank hashes")
    h = s["pins"]
    data = pin(repo/(PREFIX+BANK_LEAF),h["data"])
    order = pin(bank_dir/"ORDER.sha256",h["order"],4096)
    raw = pin(bank_dir/"receipt.json",h["receipt"],16384)
    checked = pin(repo/(PREFIX+BANK_STOCK),h["stock"],16384)
    need(order==f"{h['data']}  {PREFIX}{BANK_LEAF}\n".encode("ascii"),"wrong canonical bank source order")
    c = checked.decode("utf-8")
    need("public import RKCert.ReviewedNative."+BANK_LEAF.removesuffix(".lean") in c and
         "theorem quadratic_w0_r2_affine_literal_eq " in c and
         "theorem quadratic_w0_r2_guard29_literal_eq " in c,
         "canonical stock equality endpoints missing")
    r = json.loads(raw,object_pairs_hook=unique)
    need(r["schema"]=="sdirk8-w0-r2-factor-bank-v1" and r["selector"]==BANK_SELECTOR and
         r["generator_sha256"]==BANK_BUILDER_SHA and r["input_pins"]==BANK_INPUTS and
         r["lean_sha256"]==h["data"] and r["order_sha256"]==h["order"] and
         r["affine"]=="3D-P1" and r["guard"]=="P6-4D*P5+5D^2*P4-2D^3*P3" and
         r["D"]==449821627807829572516 and r["literal_dimensions"]=={"affine":[4,19],"Gamma":[4,29]} and
         r["power_retained_slots"]==29 and r["output_coefficient_bits"]==[290,698] and
         r["independent_slot_checks"]=={"affine":76,"Gamma":116} and
         tuple(r["observed"][k] for k in ("scalar_products","packed_products","exact_divisions"))==(1295,0,72) and
         r["observed"]["scalar_bits"]<=700,
         "bank receipt does not bind this exact linear input packet")
    count = sum(map(len,(sealraw,data,order,raw,checked)))
    rec = {"seal_sha256":seal_sha,**h}
    return data.decode("utf-8"),count,rec


def linked(B,f):
    before = B["before"]
    p = f[NS+"W0R2TapePrefix"]
    need(before(p,"def quadraticR2DropThree (p : QuadraticTimeTapes) : QuadraticTimeTapes :=",
                "def quadraticW0R2BareD")=="funj=>(pj).drop3" and
         before(p,"def quadraticW0R2BareD : QuadraticTimeTapes :=","def quadraticW0R2BareHP")==
         "quadraticR2DropThree(quadraticTapePrefix32quadraticW0R0DotCheckedTape)" and
         before(p,"def quadraticW0R2BareHP : QuadraticTimeTapes :=","theorem quadratic_w0_r2_bare_D_length")==
         "quadraticR2DropThreequadraticW0R12HPDotCheckedTape","wrong stock 29-slot cut")
    need(before(f[NS+"W0R0DotChecked"],"def quadraticW0R0DotCheckedTape : QuadraticTimeTapes :=",
                "theorem quadratic_w0_r0_dot_det_read")==
         "quadraticW0R0DotTapequadraticW0R0DotZeroRemainderquadraticW0R0DotTwoRemainderquadraticW0R0DotThreeRemainder" and
         before(f[NS+"W0R0DotTailAssembly"],"def quadraticW0R0DotTape (r0 r2 r3 : ZP) : QuadraticTimeTapes :=",
                "theorem quadratic_w0_r0_dot_det_read_of_rest")==
         "![r0,quadraticW0R0DotOneRemainder,r2,r3]","wrong paid D0 radical order")
    need(before(f[NS+"W0R12HPDotChecked"],"def quadraticW0R12HPDotCheckedTape : QuadraticTimeTapes :=",
                "theorem quadratic_w0_r12_hp_dot_checked_length")==
         "![quadraticW0R12HPDotZeroRemainder,quadraticW0R12HPDotOneRemainder,"
         "quadraticW0R12HPDotTwoRemainder,quadraticW0R12HPDotThreeRemainder]",
         "wrong paid HP radical order")
    need(before(f[NS+"TimeCarry"],"def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
                "def quadraticTapeCarryCheck")==FOLD_TEXT,"wrong stock quartic folds")


def locked(repo,bank_dir,seal,seal_sha):
    f = {k:pin(repo/(PREFIX+k+".lean"),v) for k,v in PINS.items()}
    helper = pin(repo/HELPER,HELPER_SHA)
    prior = pin(repo/HELPER_RECEIPT,HELPER_RECEIPT_SHA)
    rec = json.loads(prior,object_pairs_hook=unique)
    need(rec["generator_sha256"]==HELPER_SHA and rec["selector"]=="W0 doubled signed c2.b only",
         "unexpected immutable packing methods ancestry")
    B = {"__name__":"_rk_w0_r2_bare_pack_utilities_only","__file__":str(repo/HELPER)}
    exec(compile(helper,str(repo/HELPER),"exec"),B)
    need(B["NS"]==NS and B["PREFIX"]==PREFIX and not any(B["observed"].values()),"packing schema")
    B.update({"CAPS":dict(CAPS),"RAW":RAW,"RADIX_BITS":RADIX,"BASE":1<<RADIX})
    b,n,manifest = locked_bank(repo,bank_dir,seal,seal_sha)
    count = n+len(helper)+len(prior)+sum(map(len,f.values()))
    need(len(f)==24 and count<=CAPS["input_total_bytes"],"aggregate input cap")
    f = {k:v.decode("utf-8") for k,v in f.items()}
    linked(B,f)
    return B,f,b,count,manifest


def nums(txt,width,bits):
    tok = re.compile(rf"-?0x[0-9a-f]{{1,{(bits+3)//4}}}")
    split = txt.split(",")
    need(len(split)==width and all(tok.fullmatch(x) for x in split),"wrong signed coefficient shape")
    a = [int(x,16) for x in split]
    need(all(abs(v).bit_length()<=bits for v in a),"literal coefficient bit cap")
    return a


def tapes(B,f,bank):
    before,rows = B["before"],B["rows_of"]
    a = rows(before(bank,"def quadraticW0R2AffineLiteral : QuadraticTimeTapes :=",
                    "def quadraticW0R2Guard29Literal"),"",4)
    gamma = rows(before(bank,"def quadraticW0R2Guard29Literal : QuadraticTimeTapes :=",
                        "\nend RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace"),"",4)
    a = [nums(r,19,290) for r in a]
    gamma = [nums(r,29,698) for r in gamma]
    operands = []
    for kind,width,bits in (("R0Dot",33,1176),("R12HPDot",32,820)):
        v = []
        for label in LABELS:
            tag = "quadraticW0"+kind+label
            r = before(f[NS+"W0"+kind+label+"Data"],f"def {tag}Remainder : ZP :=",f"def {tag}Carry : ZP :=")
            need(r.startswith("[") and r.endswith("]"),"bad paid remainder delimiters")
            exact = nums(r[1:-1],width,bits)
            need(exact[:3]==[0,0,0],"unearned three-slot peel")
            v.append(exact[3:32])
        need(all(len(row)==29 for row in v),"wrong paid stripped width")
        operands.append(v)
    return a,operands[0],gamma,operands[1]


def direct(B,a,d,g,h):
    mul,guard = B["mul"],B["guard"]
    out = [0]*RAW
    for s,p,q in ((1,a,d),(-1,g,h)):
        for k,l,w in FLAT:
            for i,x in enumerate(p[k]):
                for j,y in enumerate(q[l]):
                    v = mul(x,y)
                    out[i+j] = guard(out[i+j]+(v if s==w else -v))
    return out[:KEEP],out[KEEP:]


def independently_pack(B,a,d,g,h,rem,high):
    mul,guard,total,norm = (B[k] for k in ("mul","guard","total","norm"))
    pa,pd,pg,ph = ([B["pack"](row) for row in p] for p in (a,d,g,h))

    def raw(p,q,n):
        return total((mul(p[k],q[n-k],True) for k in range(4) if 0<=n-k<4),True)

    def limb(p,q):
        return guard(raw(p,q,1)-raw(p,q,5),True)

    expr = guard(limb(pa,pd)-limb(pg,ph),True)
    split = total((B["pack"](rem),B["packshift"](B["pack"](high),KEEP)),True)
    need(expr==split,"independent signed packed difference mismatch")
    n_a,n_d,n_g,n_h = ([norm(row) for row in p] for p in (a,d,g,h))
    syn = total(mul(p[k],q[n-k]) for p,q in ((n_a,n_d),(n_g,n_h))
                for n in (1,5) for k in range(4) if 0<=n-k<4)
    bound = total((syn,norm(rem),norm(high)))
    need(bound.bit_length()<=1532 and bound<B["BASE"],"source plus split strict L1/radix cap")
    return bound.bit_length()


def emit(B,rr,high):
    return f"""module

public import RKCert.ReviewedNative.{NS}W0R2TapePrefix
public import RKCert.ReviewedNative.{NS}W0R2FactorBankData

@[expose] public section

/-! Data only: radical limb 1 of the bare A*Dflat−Gamma29*HPflat
difference, 29 retained and 28 high slots. No target or proof. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R2BareOneBase : ℕ := {hex(B["BASE"])}

def quadraticW0R2BareOneRemainder : ZP :=
  {B["fmt_list"](rr)}

def quadraticW0R2BareOneCarry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument("--selector",required=True,action="append",choices=(SEL,))
    ap.add_argument("--repo",required=True,type=Path)
    ap.add_argument("--bank-dir",required=True,type=Path)
    ap.add_argument("--bank-seal",required=True,type=Path)
    ap.add_argument("--bank-seal-sha256",required=True)
    ap.add_argument("--out",required=True,type=Path)
    args = ap.parse_args()
    need(args.selector==[SEL],"exactly one selected W=0 r2 bare limb")
    repo,bank,out = args.repo,args.bank_dir,args.out
    need(repo.is_absolute() and repo.is_dir() and not repo.is_symlink(),"absolute canonical repo")
    need(bank.is_absolute() and bank.is_dir() and not bank.is_symlink() and args.bank_seal.is_absolute(),
         "absolute paid bank and root seal required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and
         not os.path.lexists(out) and repo not in out.parents and bank not in out.parents,
         "isolated fresh output, outside repo and bank")
    B,f,bd,count,manifest = locked(repo,bank,args.bank_seal,args.bank_seal_sha256)
    a,d,g,h = tapes(B,f,bd)
    rem,high = direct(B,a,d,g,h)
    need((len(rem),len(high))==(29,28) and all(abs(v).bit_length()<=1526 for v in rem+high),
         "wrong padded split or output magnitude")
    bound = independently_pack(B,a,d,g,h,rem,high)
    need(tuple(B["observed"][k] for k in ("scalar_products","packed_products","exact_divisions"))==
         (5576,489,0),"fixed bare one comparison/count guard")
    data = emit(B,rem,high)
    order = f"{sha(data)}  {PREFIX}{LEAF}\n".encode("ascii")
    rec = {"selector":SEL,"scope":"bare r2 radical limb 1 only, no outside-scale target or H dot Q",
           "generator_sha256":sha(Path(__file__).read_bytes()),"input_total_bytes":count,
           "canonical_input_pins":{PREFIX+k+".lean":v for k,v in PINS.items()},
           "helper_pins":{HELPER:HELPER_SHA,HELPER_RECEIPT:HELPER_RECEIPT_SHA},
           "stock_factor_bank_pins":manifest,"factor_builder_sha256":BANK_BUILDER_SHA,
           "signed_expression":SIGN,"radical_limb":1,"raw_radical_fold":[[1,1],[5,-1]],
           "input_widths":{"A":19,"Dflat":29,"Gamma29":29,"HPflat":29},
           "split":[29,28],"radix_exponent":RADIX,"prefix_D0_HP":3,"external_scale_multiplies":0,
           "input_coefficient_bits":[290,1176,698,820],"output_coefficient_bit_cap":1526,
           "strict_bound_bits":bound,"caps":CAPS,"observed":B["observed"],
           "lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt = (json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt)<=CAPS["output_total_bytes"],"bare one output byte cap")
    out.mkdir(exist_ok=False)
    for name,raw in ((LEAF,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as stream:
            stream.write(raw)
    print(json.dumps({"selector":SEL,"observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__=="__main__":
    main()
