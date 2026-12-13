#!/usr/bin/env python3
"""One stripped H dot Q radical limb 1, and only the 31-slot cut.

Reuse accepted H and Q sources and the immutable generic signed
convolution and grouped Horner methods, never either old main.
No new power, cross, determinant, target, or Lean comparison.
"""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
SEL = "h-dot-q-stripped-one"
LEAF = NS+"W0R12HQDotOneData.lean"
OLD = "ai-generated/research/sdirk8-w0-r0-dot-one/"
OLD_DOT = OLD+"exact-w0-r0-dot-one.py"
OLD_RECEIPT = OLD+"receipt.json"
PACK = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py"
PACK_RECEIPT = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/receipt.json"
HELPERS = {
    OLD_DOT: "20b21ea7a7fcd4132dcebd25402eb22b2f9470dbf3e1e503ec09463f3e7abbaa",
    OLD_RECEIPT: "a060d0f175b6148a6d4d68452c49e3baaacda0af7031b3888f1c2bf439c0baa1",
    PACK: "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9",
    PACK_RECEIPT: "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4",
}
PINS = {
    NS+"W0R12HCrossZeroData": "978082e0accac0957406e34dfd950fbcf7988a2e7573b57d7b16753789ae2a3d",
    NS+"W0R12HCrossZeroChecked": "f654e9b8bbecd82cc191684d006b5510291f72b978210134a3ab3d0dad48e2f7",
    NS+"W0R12HCrossOneData": "0c53ed02f8bd8da6924117926cfad6c3a6fb3e0f4a6b5aa84fe9aeb3d9dac188",
    NS+"W0R12HCrossOneChecked": "4d9117070fd6c79d94457007eaae7450ccbe4a5e97b3b48d7cf4a7026a1ab7f5",
    NS+"W0R12HCrossTwoData": "53b99dc3ade4a01a9fc522bae82ffe0049a7c0d760cfcc9c8a85363bb8d76d15",
    NS+"W0R12HCrossTwoChecked": "30275c00fa1db5b1de387b3bfb691cab6e15402df4308e19e6ecd77c77fecf41",
    NS+"W0R12HCrossThreeData": "a0e46e0c19e922a4cdcdaaa4cb9e0d7530ef0a311dde0b90c984766ebe4fdc0f",
    NS+"W0R12HCrossThreeChecked": "04905060fdfaf5f8358c281bf9cd58e4fa3d03cc4db28e30006d227402a8b037",
    NS+"W0R12HBCrossZeroData": "cbbee8bda7354307272f9d2968f3da491577f4c03cd3a5283662905807089c74",
    NS+"W0R12HBCrossZeroChecked": "8c4c5d9537f64c844e41d606a2088e4c29125eb5ed2444ef00c46eb9e58876bd",
    NS+"W0R12HBCrossOneData": "4df7c60a8bf78970241f8dccd57f00a5f7b462431ff5ec998ff285afd60b47ee",
    NS+"W0R12HBCrossOneChecked": "1e9481e49253409eac67b29b62ba21e07c266003b17bc91b9ad78a2db0cca05c",
    NS+"W0R12HBCrossTwoData": "8ac8a6a8dba0bb6576e1c609a4a8c32b721bc1b2b25bcdcc14ecb00e8c5cc46e",
    NS+"W0R12HBCrossTwoChecked": "69bcfce64e7aa131a4e74b14281e9f6390c259ef03d0996db2587a57183d6083",
    NS+"W0R12HBCrossThreeData": "5c5beea8f45e58385e92c2e0b49a046e019fe9aa3308402835a22ad5e33aebda",
    NS+"W0R12HBCrossThreeChecked": "5480594ca695460df9e0d7519d900c79f7e6a8d87df1e6ddc6a0f10e146fa846",
    NS+"W0R12HCCrossZeroData": "b030f057c8e98c1465d46b1b28339f73731e42dba84534b945862c2b8f14f98c",
    NS+"W0R12HCCrossZeroChecked": "b36bf406ed090ce68dc047cba44a3921b4d66581e52d4b1f2e8ef9b49ff59cf4",
    NS+"W0R12HCCrossOneData": "656167d600e54112ca1289d7647bd165fc0a2dff07e7ffd64827e7bc463437c2",
    NS+"W0R12HCCrossOneChecked": "3a3027749ebd52aed4573eb5ac4d8b0c09f1418820a65c7f1803db13db303a4d",
    NS+"W0R12HCCrossTwoData": "0d8a9471dc70cea747de140b388efa791f6416364f56c0753e2476fe9fdc61e6",
    NS+"W0R12HCCrossTwoChecked": "e6e9d1361e71db3e6cc4cef0912cdc52107ab5d2c43d7302c7cde099dd9f4c54",
    NS+"W0R12HCCrossThreeData": "f1a54d6aedf613e67c572fbcf8419bccfc87f26398a1b022bd9d946261608f40",
    NS+"W0R12HCCrossThreeChecked": "9009a6a4ebc2d962b8f47c9ec56bd3f09184777d710b7172e7d6e42c67faf63b",
    NS+"W0R12HACrossAssembly": "d8e1c4ca159130cebfd68853286680ce5eba34d817475d5b67b7085ea580d007",
    NS+"W0R12HBCrossAssembly": "94d4f888b8671ab748f84b418b9b36d3f55489a7bf730f60480df2754dd511b3",
    NS+"W0R12HACrossChecked": "85f3c4ccd88857a6d77bf239b0bad1ad67a685068851e3f913ad965dd0bb3628",
    NS+"W0R12HBCrossChecked": "57f979b104aeb9fbbd8600c9ee48e446f6bfdf12c5320b9657d7f3568c766819",
    NS+"W0R12HCCrossChecked": "40900411296ba95ce1a8349bf87b05ae7a7a2c5fec22c4b89744e5a5769f4d69",
    NS+"W0R12HACrossActual": "15979c8be276e8f488d09921f71bb73836cb37a4889be067c0a3ce78aacfdd50",
    NS+"W0R12HBCrossActual": "a0e236bdd199d5c651c5e9cc7b908f76394954b45df0564a2110fefb173d2cf2",
    NS+"W0R12HCCrossActual": "b2d71f8c0146f9eb86640aaeb909fc6c82f5f5ab9ad94d07c0ba85781e6044a3",
    NS+"W0C2StrictData": "317038d682889560221a603745e08372e4bae348fc01376f66af4d8d60b7e19d",
    NS+"W0C2StrictChecked": "6cc1b096960d60b0cea864cc6929d6d5715d9ce801e0f5b939a3016b77bc7a5e",
    NS+"W0C2MassData": "730661df540649a68f2cdd5cb0242086b5128de5caed107fe984f945a89ef8d2",
    NS+"W0C2MassChecked": "2c07cc4218a0a74bbd1a2d27542858bf553b00cbff04b3999ce258725517d74d",
    NS+"W0C2ClockData": "ce642245943ffc4e1f29fd13c86926435e08dc5e8f625de25f79eca95bebc52c",
    NS+"W0C2ClockChecked": "fef6cf5c0c25dd8540505e8f7f9a1e58da4dae03900778c97ae4023077ea2b30",
    NS+"W0R12HPDotOne": "26c88c704151b14a300a60cee66b59400cb5056743260b6701728c8107783e0d",
    NS+"W0R12HCrossOne": "dc43fb2222ea8d476545eab6d012089a078f4a4864e67b4b7028a015ad72bb63",
    NS+"W0R12DotCarry": "85394d4bc92e9d7b958d1242425e23749fa1f74fed1f4a553c87b00a6f078874",
    NS+"W0R0DotRead": "fab7d258c024c61634c588460bee1fd084ce77eb36fad2ca61000c8ffa5d3f5b",
    NS+"TimeCarry": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    NS+"W0R12HQPrefix": "340f20142379a52da05ac57fdce6e894b5fa5884db8015ec54b6ff5802b0c910",
    NS+"W0R12HQDotOne": "61b5f61486c4392315c3e2687244e8ca011adf2a97dc21206d45a1c6aa4c38d2",
    "IntegerPackedExprEquality": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "IntegerPolyPacking": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "IntegerPolyRootReplay": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
}
N, RAW, RADIX = 31, 61, 1488
LABELS = ("Zero","One","Two","Three")
CAPS = {"input_file_bytes":32768,"input_total_bytes":393216,"output_total_bytes":40960,
        "scalar_products":11544,"packed_products":817,"exact_divisions":0,
        "scalar_bits":1471,"packed_bits":90751}


def need(ok,why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path,h):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=CAPS["input_file_bytes"],
         f"bad pinned input {path}")
    raw = path.read_bytes()
    need(len(raw)<=CAPS["input_file_bytes"] and sha(raw)==h,f"input mismatch {path}")
    return raw


def links(A,B,f):
    before = B["before"]
    s = f[NS+"W0R12HQPrefix"]
    need(before(s,"def quadraticW0R12HQLeft : Fin 3→QuadraticTimeTapes :=","def quadraticW0R12HQFullRight")==
         "funkj=>(quadraticW0R12HPLeftkj).drop1" and
         before(s,"def quadraticW0R12HQFullRight : Fin 3→QuadraticTimeTapes :=","def quadraticW0R12HQRight")==
         "![quadraticW0C2StrictRemainder,quadraticW0C2MassRemainder,quadraticW0C2ClockRemainder]" and
         before(s,"def quadraticW0R12HQRight : Fin 3→QuadraticTimeTapes :=","theorem quadratic_w0_r12_hq_left_split")==
         "funk=>quadraticTapePrefix31(quadraticW0R12HQFullRightk)",
         "wrong H drop, Q order, or width")
    need(before(f[NS+"W0R12HCrossOne"],
                "def quadraticTapePrefix (width : ℕ) (p : QuadraticTimeTapes) : QuadraticTimeTapes :=",
                "def quadraticCrossWidthLimbCheck")=="funi=>(pi).takewidth",
         "wrong actual Q truncation")
    need(before(f[NS+"W0R12HPDotOne"],
                "def quadraticW0R12HPLeft : Fin 3→QuadraticTimeTapes :=","def quadraticW0R12HPRight")==
         "![quadraticW0R12HACheckedTape,quadraticW0R12HBCheckedTape,quadraticW0R12HCCheckedTape]",
         "wrong H component order")
    for k in ("A","B"):
        q = "quadraticW0R12H"+k
        tag = NS+"W0R12H"+k+"Cross"
        need(before(f[tag+"Assembly"],f"def {q}Tape (r2 r3 : ZP) : QuadraticTimeTapes :=",
                    f"theorem quadratic_w0_r12_h_{k.lower()}_read_of_rest")==
             f"![{q}ZeroRemainder,{q}OneRemainder,r2,r3]" and
             before(f[tag+"Checked"],f"def {q}CheckedTape : QuadraticTimeTapes :=",
                    f"theorem quadratic_w0_r12_h_{k.lower()}_read")==
             f"{q}Tape{q}TwoRemainder{q}ThreeRemainder","wrong paid H radical order")
    q = "quadraticW0R12HC"
    need(before(f[NS+"W0R12HCCrossChecked"],f"def {q}CheckedTape : QuadraticTimeTapes :=",
                "theorem quadratic_w0_r12_h_c_prefix_read")==
         f"![{q}ZeroRemainder,{q}OneRemainder,{q}TwoRemainder,{q}ThreeRemainder]","wrong H.c radical order")
    w = f[NS+"W0R12HQDotOne"]
    need(before(w,"def quadraticW0R12HQDotOneCheck (base : ℕ) (rem high : ZP) : Bool :=",
                "theorem quadratic_w0_r12_hq_dot_one_syntax_width")==
         "quadraticDotWidthLimbCheck31quadraticW0R12HQLeftquadraticW0R12HQRight1baseremhigh",
         "wrong j1 stock comparison syntax")
    w = f[NS+"W0R12DotCarry"]
    need(before(w,"(j : Fin 4) (base : ℕ) (rem high : ZP) : Bool :=",
                "theorem quadratic_dot_width_limb_read")==
         "equalCheckbase(quadraticR0DotExprpqj)(.plus(.atomrem)(.times(.atom(shift[1]width))(.atomhigh)))",
         "wrong width-dependent carry")
    need(before(f[NS+"W0R0DotRead"],
                "def quadraticR0DotExpr (p q : Fin 3→QuadraticTimeTapes) (j : Fin 4) : Expr :=",
                "def quadraticR0DotLimbCheck")==A["DOT_TEXT"] and
         before(f[NS+"TimeCarry"],"def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
                "def quadraticTapeCarryCheck")==A["FOLD_TEXT"],"wrong stock positive dot or quartic")


def row(body,width,bits):
    tok = re.compile(rf"-?0x[0-9a-f]{{1,{bits//4}}}")
    t = body.split(",")
    need(len(t)==width and all(tok.fullmatch(s) for s in t),"wrong digit count or signed row length")
    out = [int(x,16) for x in t]
    need(all(abs(x).bit_length()<=bits for x in out),"source literal coefficient cap")
    return out


def tapes(B,f):
    before = B["before"]
    h = []
    for key,stem,bits in (("A","H",760),("B","HB",756),("C","HC",756)):
        rows = []
        for label in LABELS:
            d = "quadraticW0R12H"+key+label
            body = before(f[NS+"W0R12"+stem+"Cross"+label+"Data"],
                          f"def {d}Remainder : ZP :=",f"def {d}Carry : ZP :=")
            need(body.startswith("[") and body.endswith("]"),"bad H list delim")
            p = row(body[1:-1],32,bits)
            need(p[0]==0 and p[1]!=0,"unearned or different H drop")
            rows.append(p[1:])
        h.append(rows)
    q = []
    for label,bits in (("Strict",696),("Mass",700),("Clock",700)):
        n = "quadraticW0C2"+label
        body = before(f[NS+"W0C2"+label+"Data"],f"def {n}Remainder : QuadraticTimeTapes :=",
                      f"def {n}Carry : QuadraticTimeTapes :=")
        q.append([row(x,33,bits)[:31] for x in B["rows_of"](body,"",4)])
    need(len(h)==len(q)==3 and all(len(bank)==4 and all(len(r)==31 for r in bank) for bank in h+q),
         "wrong stripped operand widths")
    return h,q


def locked(repo):
    raw = {k:pin(repo/(PREFIX+k+".lean"),v) for k,v in PINS.items()}
    aux = {k:pin(repo/k,v) for k,v in HELPERS.items()}
    count = sum(map(len,raw.values()))+sum(map(len,aux.values()))
    need(len(raw)==48 and len(aux)==4 and count<=CAPS["input_total_bytes"],"exact source count/byte cap")
    old,paid = json.loads(aux[OLD_RECEIPT]),json.loads(aux[PACK_RECEIPT])
    need(old["generator_sha256"]==HELPERS[OLD_DOT] and old["radical_limb"]==1 and old["radix_exponent"]==1680 and
         paid["generator_sha256"]==HELPERS[PACK] and paid["selector"]=="W0 doubled signed c2.b only",
         "immutable method ancestry")
    A = {"__name__":"_rk_hq_one_signed_coefficient_methods_only","__file__":str(repo/OLD_DOT)}
    B = {"__name__":"_rk_hq_one_pack_methods_only","__file__":str(repo/PACK)}
    exec(compile(aux[OLD_DOT],str(repo/OLD_DOT),"exec"),A)
    exec(compile(aux[PACK],str(repo/PACK),"exec"),B)
    need(A["NS"]==B["NS"]==NS and A["PREFIX"]==B["PREFIX"]==PREFIX and
         (A["WIDTH"],A["RAW"],A["RADIX_BITS"])==(33,65,1680) and
         A["FLAT"]==((0,1,1),(1,0,1),(2,3,-1),(3,2,-1)) and not any(B["observed"].values()),
         "wrong method schema")
    A.update({"WIDTH":N,"RAW":RAW})
    B.update({"RAW":RAW,"RADIX_BITS":RADIX,"BASE":1<<RADIX,"CAPS":dict(CAPS)})
    f = {k:v.decode("utf-8") for k,v in raw.items()}
    links(A,B,f)
    h,q = tapes(B,f)
    return A,B,h,q,count


def emit(B,rem,high):
    return f"""module

public import RKCert.ReviewedNative.{NS}W0R12HQDotOne

@[expose] public section

/-! Data only: stripped H dot Q limb 1, 31 retained and 30 high.
No checked equality and no r1 target asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R12HQDotOneBase : ℕ := {hex(B["BASE"])}

def quadraticW0R12HQDotOneRemainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R12HQDotOneCarry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument("--selector",required=True,action="append",choices=(SEL,))
    ap.add_argument("--repo",required=True,type=Path)
    ap.add_argument("--out",required=True,type=Path)
    args = ap.parse_args()
    need(args.selector==[SEL],"one fixed stripped H dot Q limb")
    repo,out = args.repo,args.out
    need(repo.is_absolute() and repo.is_dir() and not repo.is_symlink(),"absolute canonical repo")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and
         not os.path.lexists(out) and repo not in out.parents,"isolated absent output")
    A,B,h,q,count = locked(repo)
    rem,high = A["primary"](B,h,q)
    need((len(rem),len(high))==(31,30) and all(abs(v).bit_length()<=1465 for v in rem+high),
         "wrong padded split or coefficient cap")
    bound = A["independent"](B,h,q,rem,high)
    need(bound<=1471 and tuple(B["observed"][k] for k in
         ("scalar_products","packed_products","exact_divisions"))==(11544,817,0),"fixed singleton guard")
    data = emit(B,rem,high)
    order = f"{sha(data)}  {PREFIX}{LEAF}\n".encode("ascii")
    rec = {"selector":SEL,"scope":"only stripped H dot Q radical limb 1",
           "generator_sha256":sha(Path(__file__).read_bytes()),
           "input_pins":{PREFIX+k+".lean":v for k,v in PINS.items()},"helper_pins":HELPERS,
           "input_total_bytes":count,"signed_expression":"Hbar.a*Qbar.a + Hbar.b*Qbar.b + Hbar.c*Qbar.c",
           "H_input_width":32,"H_dropped_prefix":1,"Q_input_width":33,"Q_retained_prefix":31,
           "H_limb_bits":[760,756,756],"Q_limb_bits":[696,700,700],"radical_limb":1,
           "raw_radical_fold":[[1,1],[5,-1]],"split":[31,30],"radix_exponent":RADIX,
           "output_coefficient_bit_cap":1465,"strict_bound_bits":bound,"external_scale_products":0,
           "caps":CAPS,"observed":B["observed"],"lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt = (json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt)<=CAPS["output_total_bytes"],"output byte cap")
    out.mkdir(exist_ok=False)
    for name,raw in ((LEAF,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as stream:
            stream.write(raw)
    print(json.dumps({"selector":SEL,"observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__=="__main__":
    main()
