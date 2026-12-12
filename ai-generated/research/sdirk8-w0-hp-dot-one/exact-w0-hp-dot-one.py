#!/usr/bin/env python3
"""One fixed H dot P, radical limb 1 only, at the 32-slot cut.

Use the accepted H.a/H.b/H.c remainder tapes and the already
signed plain P column. No rebuilding H, no H dot Q, no target
comparison or residual. The older main routines are not called.
"""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
INGRESS = NS+"W0R12HPDotOne"
LEAF = INGRESS+"Data.lean"
OLD = "ai-generated/research/sdirk8-w0-r0-dot-one/"
OLD_DOT = OLD+"exact-w0-r0-dot-one.py"
OLD_DOT_SHA = "20b21ea7a7fcd4132dcebd25402eb22b2f9470dbf3e1e503ec09463f3e7abbaa"
OLD_RECEIPT = OLD+"receipt.json"
OLD_RECEIPT_SHA = "a060d0f175b6148a6d4d68452c49e3baaacda0af7031b3888f1c2bf439c0baa1"
P = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/"
PACK = P+"exact-w0-c2b.py"
PACK_SHA = "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9"
PACK_RECEIPT = P+"receipt.json"
PACK_RECEIPT_SHA = "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4"
HELPERS = {OLD_DOT:OLD_DOT_SHA,OLD_RECEIPT:OLD_RECEIPT_SHA,
           PACK:PACK_SHA,PACK_RECEIPT:PACK_RECEIPT_SHA}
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
    NS+"W0C1StrictData": "71226f6ed99ca9e44fcfedfdec23026efa4ec14b1071f7d0d120ba0daaae4ef0",
    NS+"W0C1StrictChecked": "2c3f845568fd54e1ccd7143ab6b84dd8bee262047f08e5537b0a4f98ca8c14d0",
    NS+"W0C1MassData": "6dbd58bb3a3b7f929bb7c0efb492046709d70d58f6f7dedc3b878a52ece41e77",
    NS+"W0C1MassChecked": "51270ba99d01277b9e936a42eb812f69aa6537dabc551f413e28ec40ce85ef81",
    NS+"W0C1ClockData": "a42901ddeb506f63f22e463a7b655e2dcc4fecc3508f4c3427da9e09f23182ac",
    NS+"W0C1ClockChecked": "24760b8c70cee0ff3a2a37d52e034e5eaaed2c856e802aacb274ab4c4c3339b1",
    NS+"W0C1Support": "81bf417011436e25a871240a3234c534c35eabb94003559d8bc79de90b56b87c",
    NS+"W0R0DotRead": "fab7d258c024c61634c588460bee1fd084ce77eb36fad2ca61000c8ffa5d3f5b",
    NS+"TimeCarry": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "IntegerPackedExprEquality": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "IntegerPolyPacking": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "IntegerPolyRootReplay": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    NS+"W0R12DotCarry": "85394d4bc92e9d7b958d1242425e23749fa1f74fed1f4a553c87b00a6f078874",
    NS+"W0R12HPDotOne": "26c88c704151b14a300a60cee66b59400cb5056743260b6701728c8107783e0d",
    NS+"W0R12HPDotPhysical": "38b8185d7ba8a11d40fc5cf8927e11f927b337058911e12f7a6f4632bbb41525",
}
N, RAW, RADIX_BITS = 32, 60, 1280
CAPS = {"input_file_bytes":32768,"input_total_bytes":327680,"output_total_bytes":32768,
        "scalar_products":10892,"packed_products":796,"exact_divisions":0,
        "scalar_bits":1228,"packed_bits":76800}
WORDS = ("Zero","One","Two","Three")
ARMS = ("![quadraticW0R12HACheckedTape,quadraticW0R12HBCheckedTape,quadraticW0R12HCCheckedTape]",
        "![quadraticW0C1StrictTape,quadraticW0C1MassTape,quadraticW0C1ClockTape]")


def need(ok, why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path,digest):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=CAPS["input_file_bytes"],
         f"bad immutable input {path}")
    raw = path.read_bytes()
    need(len(raw)<=CAPS["input_file_bytes"] and sha(raw)==digest, f"pin mismatch {path}")
    return raw


def linked(B,A,f):
    before = B["before"]
    j = f[INGRESS]
    need(before(j,"def quadraticW0R12HPLeft : Fin 3→QuadraticTimeTapes :=","def quadraticW0R12HPRight")==ARMS[0]
         and before(j,"def quadraticW0R12HPRight : Fin 3→QuadraticTimeTapes :=",
                    "def quadraticW0R12HPDotOneCheck")==ARMS[1]
         and before(j,"def quadraticW0R12HPDotOneCheck (base : ℕ) (rem high : ZP) : Bool :=",
                    "theorem quadratic_w0_r12_hp_dot_one_syntax_width")==
         "quadraticDotWidthLimbCheck32quadraticW0R12HPLeftquadraticW0R12HPRight1baseremhigh",
         "wrong H dot P order or selected limb")
    d = f[NS+"W0R12DotCarry"]
    need(before(d,"(j : Fin 4) (base : ℕ) (rem high : ZP) : Bool :=",
                "theorem quadratic_dot_width_limb_read")==
         "equalCheckbase(quadraticR0DotExprpqj)(.plus(.atomrem)(.times(.atom(shift[1]width))(.atomhigh)))",
         "wrong width-dependent carry")
    need(before(f[NS+"W0R0DotRead"],
                "def quadraticR0DotExpr (p q : Fin 3→QuadraticTimeTapes) (j : Fin 4) : Expr :=",
                "def quadraticR0DotLimbCheck")==A["DOT_TEXT"] and
         before(f[NS+"TimeCarry"],"def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
                "def quadraticTapeCarryCheck")==A["FOLD_TEXT"],
         "wrong stock positive dot or quartic fold")
    for key in ("A","B"):
        q = "quadraticW0R12H"+key
        file = f[NS+"W0R12H"+key+"CrossAssembly"]
        need(before(file,f"def {q}Tape (r2 r3 : ZP) : QuadraticTimeTapes :=",
                    f"theorem quadratic_w0_r12_h_{key.lower()}_read_of_rest")==
             f"![{q}ZeroRemainder,{q}OneRemainder,r2,r3]","wrong H component prefix order")
        qfile = f[NS+"W0R12H"+key+"CrossChecked"]
        need(before(qfile,f"def {q}CheckedTape : QuadraticTimeTapes :=",
                    f"theorem quadratic_w0_r12_h_{key.lower()}_read")==
             f"{q}Tape{q}TwoRemainder{q}ThreeRemainder","wrong H component tail order")
    q = "quadraticW0R12HC"
    need(before(f[NS+"W0R12HCCrossChecked"], f"def {q}CheckedTape : QuadraticTimeTapes :=",
                "theorem quadratic_w0_r12_h_c_prefix_read")==
         f"![{q}ZeroRemainder,{q}OneRemainder,{q}TwoRemainder,{q}ThreeRemainder]",
         "wrong H.c order")


def numbers(parts,width,bits):
    token = re.compile(rf"-?0x[0-9a-f]{{1,{(bits+3)//4}}}")
    need(len(parts)==width and all(token.fullmatch(v) for v in parts),"wrong signed row width")
    out = [int(v,16) for v in parts]
    need(all(abs(v).bit_length()<=bits for v in out),"literal coefficient bit cap")
    return out


def load_tapes(B,f):
    h = []
    for key,bits in (("A",950),("B",949),("C",950)):
        k = "H" if key=="A" else "H"+key
        bank = []
        for label in WORDS:
            root = f"quadraticW0R12H{key}{label}"
            vals = B["before"](f[NS+"W0R12"+k+"Cross"+label+"Data"],
                               f"def {root}Remainder : ZP :=",f"def {root}Carry : ZP :=")
            need(vals.startswith("[") and vals.endswith("]"),"bad H list delimiters")
            bank.append(numbers(vals[1:-1].split(","),N,bits))
        h.append(bank)
    p = []
    stop = "\nend RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace"
    for label,width,bits in (("Strict",29,262),("Mass",28,263),("Clock",28,262)):
        pair = B["before"](f[NS+"W0C1"+label+"Data"],
                           f"def quadraticW0C1{label}Tape : QuadraticTimeTapes :=",stop)
        rows = B["rows_of"](pair,"",4)
        p.append([numbers(row.split(","),width,bits) for row in rows])
    return h,p


def locked(repo):
    blobs = {k:pin(repo/(PREFIX+k+".lean"),v) for k,v in PINS.items()}
    tools = {k:pin(repo/k,v) for k,v in HELPERS.items()}
    count = sum(len(v) for v in blobs.values())+sum(len(v) for v in tools.values())
    need(len(blobs)==47 and len(tools)==4 and count<=CAPS["input_total_bytes"],"aggregate input byte cap")
    old, paid = json.loads(tools[OLD_RECEIPT]),json.loads(tools[PACK_RECEIPT])
    need(old["generator_sha256"]==OLD_DOT_SHA and old["radical_limb"]==1 and
         old["radix_exponent"]==1680 and
         paid["generator_sha256"]==PACK_SHA and paid["selector"]=="W0 doubled signed c2.b only",
         "helper source ancestry mismatch")
    A = {"__name__":"_rk_w0_hp_one_dot_methods_only","__file__":str(repo/OLD_DOT)}
    B = {"__name__":"_rk_w0_hp_one_pack_methods_only","__file__":str(repo/PACK)}
    exec(compile(tools[OLD_DOT],str(repo/OLD_DOT),"exec"),A)
    exec(compile(tools[PACK],str(repo/PACK),"exec"),B)
    need(A["NS"]==B["NS"]==NS and A["PREFIX"]==B["PREFIX"]==PREFIX and
         (A["WIDTH"],A["RAW"],A["RADIX_BITS"])==(33,65,1680) and
         A["FLAT"]==((0,1,1),(1,0,1),(2,3,-1),(3,2,-1)) and not any(B["observed"].values()),
         "locked two-method schema")
    A.update({"WIDTH":N,"RAW":RAW})
    B.update({"RAW":RAW,"RADIX_BITS":RADIX_BITS,"BASE":1<<RADIX_BITS,"CAPS":dict(CAPS)})
    f = {k:v.decode("utf-8") for k,v in blobs.items()}
    linked(B,A,f)
    h,p = load_tapes(B,f)
    return A,B,h,p,count


def emit(B,rem,high):
    return f"""module

public import RKCert.ReviewedNative.{INGRESS}

@[expose] public section

/-! Data only: H dot P, radical limb 1, exact 32 retained and
28 high slots. No comparison or physical residual asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R12HPDotOneBase : ℕ := {hex(B["BASE"])}

def quadraticW0R12HPDotOneRemainder : ZP :=
  {B["fmt_list"](rem)}

def quadraticW0R12HPDotOneCarry : ZP :=
  {B["fmt_list"](high)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--selector",required=True,action="append",choices=("h-dot-p-one",))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(args.selector==["h-dot-p-one"],"one fixed H dot P selector")
    need(args.repo.is_absolute() and args.repo.is_dir() and not args.repo.is_symlink(),
         "absolute canonical repo required")
    out = args.out
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink()
         and not os.path.lexists(out),"isolated absent output required")

    A,B,h,p,count = locked(args.repo)
    rem,high = A["primary"](B,h,p)
    need((len(rem),len(high))==(32,28) and all(abs(v).bit_length()<=1222 for v in rem+high),
         "padded split or output bit cap")
    bound = A["independent"](B,h,p,rem,high)
    need(bound<=1228,"tight source plus target syntax norm")
    need(tuple(B["observed"][k] for k in ("scalar_products","packed_products","exact_divisions"))==
         (10892,796,0),"fixed singleton operation counts")
    data = emit(B,rem,high)
    order = f"{sha(data)}  {PREFIX}{LEAF}\n".encode("ascii")
    rec = {"selector":"h-dot-p-one","scope":"one H dot P radical limb only; no H dot Q, residual or Lean",
           "generator_sha256":sha(Path(__file__).read_bytes()),
           "input_pins":{PREFIX+k+".lean":v for k,v in PINS.items()},"helper_pins":HELPERS,
           "input_total_bytes":count,"signed_expression":"H.a*P.a + H.b*P.b + H.c*P.c",
           "radical_limb":1,"raw_radical_fold":[[1,1],[5,-1]],"radix_exponent":RADIX_BITS,
           "left_widths":[32,32,32],"right_widths":[29,28,28],"split":[32,28],
           "H_input_coefficient_bits":[950,949,950],"P_input_coefficient_bits":[262,263,262],
           "output_coefficient_bit_cap":1222,"strict_bound_bits":bound,"external_scale_multiplies":0,
           "caps":CAPS,"observed":B["observed"],"lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt = (json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt)<=CAPS["output_total_bytes"],"output cap")
    out.mkdir(exist_ok=False)
    for name,raw in ((LEAF,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as stream:
            stream.write(raw)
    print(json.dumps({"selector":"h-dot-p-one","observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__ == "__main__":
    main()
