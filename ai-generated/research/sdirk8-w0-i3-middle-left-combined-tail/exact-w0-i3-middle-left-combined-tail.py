#!/usr/bin/env python3
"""Materialize only one of the three unfilled combined W=0 left-x prefixes."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import re

PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
DATA = PREFIX+NS+"W0I3MiddleLeftOneData.lean"
OLD = "ai-generated/research/sdirk8-w0-i3-middle-left-one/"
PARSER = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/"
PINS = {
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPolyPacking.lean": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPolyRootReplay.lean": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticStrippedCentreData.lean": "f592b96f574b2e158a346fdb78a76d256e2d8fd2e3db453761d3d901533c19c2",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry.lean": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftDotFitChecked.lean": "e04245d4c0c7097e8bac9bb836a9cdf02ac63879396e0c97692bd20383234927",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftIngress.lean": "32d77da6d075f606309372d712962e874f64f0c16055beafb5754550625fcb47",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftLimbOne.lean": "4de6df751fbaee50676077580bb841aecd99db4f274c2e8fffcb1a17ac8b564b",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftOneChecked.lean": "88fbe71daf8f1c6765d7e97f79779589141d548ab9df686f69e288cb141d9c50",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftOneData.lean": "604836aa4efafced527172cc5e4a58122dded26902d7edd0f10620266b0c8261",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftSelectedRead.lean": "d5ed1240fce71abbb342132c50df482303895a1bc9cc5bc12959ee0b9286be97",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CommonTargetRead.lean": "74e4d3b5f78a2947f76d6a78d1cbb4a4b1a80ad5beab955c0205514270c74143",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DenominatorPalette.lean": "0774dc0de1ae5e2ba33636d6b2437fc255c51ef51d605e0d0693c9902cb9e8ac",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossOne.lean": "dc43fb2222ea8d476545eab6d012089a078f4a4864e67b4b7028a015ad72bb63",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TargetPalette.lean": "1a913d8358093718a44ded270fe4529e5d7b7619abf09c389b13e689a8895b97",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TargetRead.lean": "0723bad73b8f195980fc6cdb0a3d75c7822f8a7111c4f62bebf34db214c06312",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py": "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/receipt.json": "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4",
    "ai-generated/research/sdirk8-w0-i3-middle-left-one/exact-w0-i3-middle-left-one.py": "66e5a73310e5e82a13ef741f00757801dde1a07299f6f4caf6b7d2f66dd26816",
    "ai-generated/research/sdirk8-w0-i3-middle-left-one/ORDER.sha256": "dd355f35d7b4554e9e36b3e0187c499eeaae19eed7e76bc8eccd97f72b7fab8e",
    "ai-generated/research/sdirk8-w0-i3-middle-left-one/receipt.json": "d26f2028954cedb9889f25b074aca01a1c6a47dd5102c30b269820342c0f7e74"
}
SELECTORS = {
    "combined-zero": (0,"Zero",((0,1),(4,-1),(6,-10)),2661),
    "combined-two": (2,"Two",((2,1),(4,10),(6,99)),3681),
    "combined-three": (3,"Three",((3,1),(5,10)),3141),
}
N, BITS = 15, 1344
OBS = {"scalar_products":0,"scalar_bits":0,"packed_products":0,"exact_divisions":0}
LIMIT = None


def need(ok,why):
    if not ok:
        raise SystemExit(why)


def sha(s):
    return hashlib.sha256(s).hexdigest()


def pin(root,name,h):
    p = root/name
    need(p.is_file() and not p.is_symlink() and p.stat().st_size <= 65536,f"bad input file {name}")
    b = p.read_bytes()
    need(len(b) <= 65536 and sha(b)==h,f"bad input hash {name}")
    return b


def check(x):
    n = abs(x).bit_length()
    need(n <= BITS,"scalar register bound")
    OBS["scalar_bits"] = max(OBS["scalar_bits"],n)
    return x


def mul(x,y):
    OBS["scalar_products"] += 1
    need(LIMIT is not None and OBS["scalar_products"] <= LIMIT,"selected scalar ledger")
    return check(x*y)


def signed(k,x):
    if not k:
        return 0
    if k == 1:
        return x
    if k == -1:
        return -x
    return mul(k,x)


def lexical_methods(raw):
    scope = {"need":need,"re":re,"check":check}
    for name, names in ((PARSER+"exact-w0-c2b.py",("before","rows_of")),
                        (OLD+"exact-w0-i3-middle-left-one.py",("children","pairs"))):
        tree = ast.parse(raw[name],filename=name)
        defs = [x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name in names]
        need(tuple(x.name for x in defs)==names,"unchanged lexical helper schema")
        # Bind only the four hash-pinned lexical functions. No old main is loaded or called.
        exec(compile(ast.Module(body=defs,type_ignores=[]),name,"exec"),scope)
    return scope


def read_inputs(raw):
    def src(name):
        return raw[PREFIX+NS+name+".lean"].decode("utf-8")

    h = lexical_methods(raw)
    before, rows, children, pairs = (h[x] for x in ("before","rows_of","children","pairs"))
    accepted = json.loads(raw[OLD+"receipt.json"])
    need(accepted["generator_sha256"] == PINS[OLD+"exact-w0-i3-middle-left-one.py"]
         and accepted["order_sha256"] == PINS[OLD+"ORDER.sha256"] and accepted["data_sha256"] == PINS[DATA]
         and accepted["radical_limb"]==1 and accepted["retained"]==15 and
         accepted["observed"]["scalar_bits"]==797, "wrong checked input fixture receipt")
    pp = json.loads(raw[PARSER+"receipt.json"])
    need(pp["generator_sha256"] == PINS[PARSER+"exact-w0-c2b.py"],"wrong ancestor parser")
    text = src("W0I3MiddleLeftOneData")
    tape = []
    for arm,stop in (("Clock","WedgeTape"),("Wedge","OneBase")):
        body = before(text,f"def quadraticW0I3MiddleLeft{arm}Tape : QuadraticTimeTapes :=",
                      f"def quadraticW0I3MiddleLeft{stop}")
        limbs = []
        for row in rows(body,"",4):
            tokens = row.split(",")
            need(len(tokens)==N and all(re.fullmatch(r"-?0x[0-9a-f]{1,200}",t) for t in tokens),
                 "bad paid arm input shape")
            bits = tuple(check(int(t,16)) for t in tokens)
            need(all(abs(x).bit_length()<=797 for x in bits),"paid arm bit cap")
            limbs.append(bits)
        tape.append(list(zip(*limbs)))

    file = "def quadraticStrippedCentreQ : Fin 3 → Fin 30 → Fin 4 → ℤ × ℕ :="
    branches = children(before(src("StrippedCentreData"),file,"\nend RKResearch"),3)
    row0,row2 = (rows(branches[i],"!",30) for i in (0,2))
    need(pairs(row2[0])==[(0,1)]*4,"wrong q2 shift")
    pow13 = [1]
    for _ in range(30):
        pow13.append(mul(pow13[-1],13))
    pal0,pal2 = src("W0R0DenominatorPalette"),src("W0R2TargetPalette")
    palate = before(pal0,"def quadraticW0R0DenPalette : Fin 30→ℕ :=","def quadraticW0R0DenIndex")
    need(palate.startswith("![") and palate.endswith("]"),"bad palette delimiters")
    toks = palate[2:-1].split(",")
    need(len(toks)==30 and all(re.fullmatch(r"0x[0-9a-f]{1,28}",x) for x in toks)
         and [int(x,16) for x in toks]==pow13[1:],"wrong exact denominator palette")
    q = []
    for row,pal,tag,size,off in ((row0,pal0,"R0",30,0),(row2,pal2,"R2",29,1)):
        short = []
        body = before(pal,f"def quadraticW0{tag}DenIndex : Fin {size}→Fin 4→Fin {size} :=",
                      f"def quadraticW0{tag}DenExponent")
        indexes = rows(body,"!",size)
        for j in range(N):
            tok = indexes[j].split(",")
            need(len(tok)==4 and all(re.fullmatch(r"[0-9]{1,2}",s) for s in tok),"bad denominator exponent")
            e = [int(s)+1 for s in tok]
            srcpairs = pairs(row[j+off])
            need(all(1<=k<=size and den==pow13[k] for (_,den),k in zip(srcpairs,e)),"q denominator mismatch")
            p = tuple(mul(n,pow13[size-k]) for (n,_),k in zip(srcpairs,e))
            need(all(abs(x).bit_length()<=512 for x in p),"q prefix bit cap")
            short.append(p)
        q.append(short)
    cut = "".join(src("W0I3MiddleLeftIngress").split())
    pick = "".join(src("W0I3MiddleLeftLimbOne").split())
    sel = "".join(src("W0I3MiddleLeftSelectedRead").split())
    need("quadraticTapePrefix15quadraticW0R0SmallTape" in cut
         and "quadraticTapePrefix15quadraticW0R2SmallTape" in cut
         and ".coeff13(quadraticTapeProductExprquadraticW0I3LeftQ2TapeWj)" in pick
         and "quadraticW0I3MiddleLeftExprquadraticW0I3MiddleLeftClockTapequadraticW0I3MiddleLeftWedgeTapej" in sel,
         "wrong selected live expression, prefix, or 13 scale")
    tc = before(src("TimeCarry"),
                "def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
                "def quadraticTapeCarryCheck")
    need(tc=="letc:=quadraticRawTapeProductpq![.minus(.minus(c0)(c4))(.coeff10(c6)),.minus(c1)(c5),"
             ".plus(.plus(c2)(.coeff10(c4)))(.coeff99(c6)),.plus(c3)(.coeff10(c5))]",
         "stock quartic fold drift")
    return q[0], q[1], tape[0], tape[1]


def primary(a,b,selected):
    val = [0]*N
    for power,weight in selected:
        raw = [0]*N
        for r in range(4):
            s = power-r
            if 0<=s<4:
                for i,z in enumerate(a):
                    for j,y in enumerate(b[:N-i]):
                        raw[i+j] = check(raw[i+j]+mul(z[r],y[s]))
        for k,v in enumerate(raw):
            val[k] = check(val[k]+signed(weight,v))
    return val


def fold_column(j):
    entries = []
    for old in range(7):
        p = [int(k==old) for k in range(7)]
        for i in (6,5,4):
            p[i-2] = check(p[i-2]+mul(10,p[i]))
            p[i-4] = check(p[i-4]-p[i])
        entries.append(p[j])
    return entries


def independent(a,b,col):
    val = []
    for k in range(N):
        raw = [0]*7
        for i in range(k,-1,-1):
            for r in (3,2,1,0):
                for s in (3,2,1,0):
                    if col[r+s]:
                        raw[r+s] = check(raw[r+s]+mul(a[i][r],b[k-i][s]))
        x = 0
        for w,y in zip(col,raw):
            x = check(x+signed(w,y))
        val.append(x)
    return val


def difference(a,b):
    return [check(x-mul(13,y)) for x,y in zip(a,b)]


def emit(label,j,lst):
    return f"""module

public import RKCert.ReviewedNative.{NS}W0I3MiddleLeftSelectedRead

@[expose] public section

/-! One 15-slot fixture: the combined left-x core radical limb {j}.
The shared operands and prior limb one are unchanged. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0I3MiddleLeftCombined{label}Remainder : ZP :=
  [{",".join(hex(x) for x in lst)}]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
"""


def run():
    global LIMIT
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument("--selector",choices=tuple(SELECTORS),action="append",required=True)
    p.add_argument("--repo",action="append",required=True)
    p.add_argument("--out",action="append",required=True)
    a = p.parse_args()
    need(len(a.selector)==len(a.repo)==len(a.out)==1,"one fixed invocation, no repeats or batches")
    sel = a.selector[0]
    j,label,spec,LIMIT = SELECTORS[sel]
    root,out = Path(a.repo[0]),Path(a.out[0])
    need(root.is_absolute() and root.is_dir(),"canonical absolute repo")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and
         not os.path.lexists(out) and not out.resolve().is_relative_to(root.resolve()),"isolated absent output")
    need(len(PINS)==20,"exact source pin count")
    raw = {path:pin(root,path,h) for path,h in PINS.items()}
    ibytes = sum(map(len,raw.values()))
    need(ibytes<=262144,"aggregate input cap")
    q0,q2,Ndot,Wdot = read_inputs(raw)
    v = difference(primary(q0,Ndot,spec),primary(q2,Wdot,spec))
    col = fold_column(j)
    need(tuple((i,w) for i,w in enumerate(col) if w)==spec,"independent radical fold disagrees")
    other = difference(independent(q0,Ndot,col),independent(q2,Wdot,col))
    need(v==other and len(v)==N and OBS["scalar_products"]==LIMIT,"selected prefix or exact count mismatch")
    module = NS+"W0I3MiddleLeftCombined"+label+"Data.lean"
    data = emit(label,j,v).encode("utf-8")
    order = (sha(data)+"  "+PREFIX+module+"\n").encode("ascii")
    receipt = {
        "status":"PASS", "selector":sel, "radical_limb":j, "retained":N,
        "generator_sha256":sha(Path(__file__).read_bytes()),"input_pins":PINS,"input_bytes":ibytes,
        "caps":{"scalar_products":LIMIT,"scalar_bits":BITS,"packed_products":0,"exact_divisions":0},
        "observed":OBS,"data_sha256":sha(data),"order_sha256":sha(order),
        "scope":"one combined core prefix only; no shared fixture reemitted; no Lean run",
    }
    rb = (json.dumps(receipt,sort_keys=True,indent=2)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(rb)<=16384,"sealed output cap")
    out.mkdir()
    (out/module).write_bytes(data)
    (out/"ORDER.sha256").write_bytes(order)
    (out/"receipt.json").write_bytes(rb)
    print(f"PASS {sel} {OBS['scalar_products']}/0/0 bits {OBS['scalar_bits']} data {sha(data)} receipt {sha(rb)}")


if __name__=="__main__":
    run()
