#!/usr/bin/env python3
"""One unpaid W=0 slot-3 z combined prefix, no fixture or z¹ replay."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import re

PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
M = "W0I3MiddleLeftMass"
DATA = PREFIX+NS+M+"OneData.lean"
X = "ai-generated/research/sdirk8-w0-i3-middle-left-one/exact-w0-i3-middle-left-one.py"
FOLD = "ai-generated/research/sdirk8-w0-i3-middle-left-combined-tail/exact-w0-i3-middle-left-combined-tail.py"
LEX = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/"
PARSER = LEX+"exact-w0-c2b.py"
ONE = "ai-generated/research/sdirk8-w0-i3-middle-left-mass-one/"
PINS = {
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPolyPacking.lean": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPolyRootReplay.lean": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticStrippedCentreData.lean": "f592b96f574b2e158a346fdb78a76d256e2d8fd2e3db453761d3d901533c19c2",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry.lean": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassCombinedTailRead.lean": "c01ef64c46b8f7f842d5db17fee87c4d83b5c539cdbd9ae249cc3165d4c02645",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassDotFitChecked.lean": "2ee13d5b685baaf001f355a4fd6939fccc21f120f92989fb728063f723f7b035",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassDotRead.lean": "5914538f2c5a8546a1c31fc3dcebfc5e0fb999c29e66c2dbb2a2d76a03a13ed0",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassIngress.lean": "ed9842d830ac659816523701304358f63c19fa35c558626ae6075f96874bf38a",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassLimbOne.lean": "320e4bae77a4a5289c99a5406adb156d71961fcdf7b3a273caf4667b5677743f",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassOneChecked.lean": "1627cac23db769903f7bce2c1dcdf48ecaa9451f98a010f61fbb96ebac4b3cf3",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassOneData.lean": "de8e7aadcade981791ed56da3045f4c043a84dd3803784e9e1eb5141146bf5ed",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CommonTargetRead.lean": "74e4d3b5f78a2947f76d6a78d1cbb4a4b1a80ad5beab955c0205514270c74143",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DenominatorPalette.lean": "0774dc0de1ae5e2ba33636d6b2437fc255c51ef51d605e0d0693c9902cb9e8ac",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TargetPalette.lean": "1a913d8358093718a44ded270fe4529e5d7b7619abf09c389b13e689a8895b97",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TargetRead.lean": "0723bad73b8f195980fc6cdb0a3d75c7822f8a7111c4f62bebf34db214c06312",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py": "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/receipt.json": "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4",
    "ai-generated/research/sdirk8-w0-i3-middle-left-combined-tail/exact-w0-i3-middle-left-combined-tail.py": "dbf11b1edcc09faa1ca92af7721e3b0ab118d87d706b24e528a1753d5b6e017f",
    "ai-generated/research/sdirk8-w0-i3-middle-left-mass-one/ORDER.sha256": "28798f570da05f36f63bb0e46f21908f4205abd6e6112774992361468e3b9a82",
    "ai-generated/research/sdirk8-w0-i3-middle-left-mass-one/exact-w0-i3-middle-left-mass-one.py": "cbdfa5ef75c5cefffe08cba7108bef6650b28639ee0955252cb91b20ae7f89d5",
    "ai-generated/research/sdirk8-w0-i3-middle-left-mass-one/receipt.json": "defe9059e82cd35c1409ea7dbe72cba7d6f450e6a8b895cb9862f93010cee2cf",
    "ai-generated/research/sdirk8-w0-i3-middle-left-one/exact-w0-i3-middle-left-one.py": "66e5a73310e5e82a13ef741f00757801dde1a07299f6f4caf6b7d2f66dd26816"
}
SELECTORS = {
    "combined-zero": (0,"Zero",((0,1),(4,-1),(6,-10)),2995),
    "combined-three": (3,"Three",((3,1),(5,10)),3539),
    "combined-two": (2,"Two",((2,1),(4,10),(6,99)),4147),
}
N,BITS = 16,1344
OBS = {"scalar_products":0,"scalar_bits":0,"packed_products":0,"exact_divisions":0}
LIMIT = None


def need(ok,msg):
    if not ok:
        raise SystemExit(msg)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def pin(root,name,digest):
    p = root/name
    need(p.is_file() and not p.is_symlink() and p.stat().st_size<=131072,"bad immutable source "+name)
    s = p.read_bytes()
    need(len(s)<=131072 and sha(s)==digest,"pin mismatch "+name)
    return s


def check(x):
    n=abs(x).bit_length()
    need(n<=BITS,"scalar bit guard")
    OBS["scalar_bits"]=max(n,OBS["scalar_bits"])
    return x


def mul(x,y):
    OBS["scalar_products"]+=1
    need(LIMIT is not None and OBS["scalar_products"]<=LIMIT,"exclusive selector product guard")
    return check(x*y)


def helper_functions(raw):
    h={"need":need,"check":check,"mul":mul,"re":re,"N":N}
    for f,names in (
        (PARSER,("before","rows_of")),
        (X,("children","pairs")),
        (FOLD,("signed","primary","fold_column","independent","difference")),
    ):
        tree=ast.parse(raw[f],filename=f)
        defs=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in names]
        need(tuple(n.name for n in defs)==names,"unchanged helper schema")
        # Neither historical main, inputs, fixtures, nor old output choices are loaded.
        exec(compile(ast.Module(body=defs,type_ignores=[]),f,"exec"),h)
    return h


def read_inputs(raw,h):
    before,rows,children,pairs=(h[k] for k in ("before","rows_of","children","pairs"))

    def src(s):
        return raw[PREFIX+NS+s+".lean"].decode()
    m=json.loads(raw[ONE+"receipt.json"])
    c=json.loads(raw[LEX+"receipt.json"])
    need(m["status"]=="PASS" and m["selector"]=="w0-i3-middle-left-z-one"
         and m["data_sha256"]==PINS[DATA] and m["order_sha256"]==PINS[ONE+"ORDER.sha256"]
         and raw[ONE+"ORDER.sha256"]==(PINS[DATA]+"  "+DATA+"\n").encode()
         and m["generator_sha256"]==PINS[ONE+"exact-w0-i3-middle-left-mass-one.py"]
         and (m["retained"],m["radical_limb"])==(16,1)
         and c["generator_sha256"]==PINS[PARSER], "incorrect exact source receipts")

    arms=[]
    for arm,stop in (("Clock","WedgeTape"),("Wedge","OneBase")):
        p=before(src(M+"OneData"),f"def quadraticW0I3MiddleLeftMass{arm}Tape : QuadraticTimeTapes :=",
                 "def quadraticW0I3MiddleLeftMass"+stop)
        a=[]
        for w in rows(p,"",4):
            tok=w.split(",")
            need(len(tok)==16 and all(re.fullmatch(r"-?0x[0-9a-f]{1,192}",x) for x in tok),
                 "shared dot tape shape")
            a.append([check(int(x,16)) for x in tok])
        arms.append(list(zip(*a)))

    begin="def quadraticStrippedCentreQ : Fin 3 → Fin 30 → Fin 4 → ℤ × ℕ :="
    branches=children(before(src("StrippedCentreData"),begin,"\nend RKResearch"),3)
    raw0,raw2=(rows(branches[k],"!",30) for k in (0,2))
    need(pairs(raw2[0])==[(0,1)]*4,"wrong q2 structural shift")
    p13=[1]
    for _ in range(30):
        p13.append(mul(p13[-1],13))
    pal0,pal2=src("W0R0DenominatorPalette"),src("W0R2TargetPalette")
    ps=before(pal0,"def quadraticW0R0DenPalette : Fin 30→ℕ :=","def quadraticW0R0DenIndex")
    need(ps.startswith("![") and ps.endswith("]"),"denominator palette framing")
    vals=ps[2:-1].split(",")
    need(len(vals)==30 and all(re.fullmatch(r"0x[0-9a-f]{1,28}",x) for x in vals)
         and [int(x,16) for x in vals]==p13[1:],"denominator palette mismatch")
    q=[]
    for packed,pal,k,size,off in ((raw0,pal0,0,30,0),(raw2,pal2,2,29,1)):
        ix=rows(before(pal,f"def quadraticW0R{k}DenIndex : Fin {size}→Fin 4→Fin {size} :=",
                       f"def quadraticW0R{k}DenExponent"),"!",size)
        t=[]
        for j in range(16):
            tok=ix[j].split(",")
            need(len(tok)==4 and all(re.fullmatch(r"[0-9]{1,2}",s) for s in tok),"denominator index shape")
            ex=[int(s)+1 for s in tok]
            inp=pairs(packed[j+off])
            need(all(1<=b<=size and d==p13[b] for (_,d),b in zip(inp,ex)),"denominator mismatch")
            coeff=tuple(mul(x,p13[size-e]) for (x,_),e in zip(inp,ex))
            need(all(abs(x).bit_length()<=512 for x in coeff),"signed q input bound")
            t.append(coeff)
        q.append(t)

    tin="".join(src(M+"Ingress").split())
    expr="".join(src(M+"LimbOne").split())
    out="".join(src(M+"CombinedTailRead").split())
    need("quadraticTapePrefix16quadraticW0R0SmallTape" in tin
         and "quadraticTapePrefix16quadraticW0R2SmallTape" in tin
         and ".coeff13(quadraticTapeProductExprquadraticW0I3LeftMassQ2TapeWj)" in expr
         and "quadraticW0I3MiddleLeftMassExprquadraticW0I3MiddleLeftMassClockTape"
             "quadraticW0I3MiddleLeftMassWedgeTapej" in out
         and "(quadraticW0I3MiddleLeftMassOutputExprj)).take16=r" in out,
         "stock combined read or shift mismatch")
    tc=before(src("TimeCarry"),"def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
              "def quadraticTapeCarryCheck")
    need(tc=="letc:=quadraticRawTapeProductpq![.minus(.minus(c0)(c4))(.coeff10(c6)),.minus(c1)(c5),"
         ".plus(.plus(c2)(.coeff10(c4)))(.coeff99(c6)),.plus(c3)(.coeff10(c5))]",
         "quartic fold drift")
    return q[0],q[1],arms[0],arms[1]


def emit(label,j,values):
    return f"""module

public import RKCert.ReviewedNative.{NS}{M}OneData

@[expose] public section

/-! One 16-slot candidate: middle slot 3 z, radical limb {j}.
No dot fixture, p3.x data, or paid z¹ result is copied. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0I3MiddleLeftMassCombined{label}Remainder : ZP :=
  [{",".join(map(hex,values))}]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
"""


def main():
    global LIMIT
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument("--selector",choices=tuple(SELECTORS),action="append",required=True)
    ap.add_argument("--repo",action="append",required=True)
    ap.add_argument("--out",action="append",required=True)
    a=ap.parse_args()
    need(len(a.selector)==len(a.repo)==len(a.out)==1,"one selector and distinct absent output")
    sel=a.selector[0]
    j,label,spec,LIMIT=SELECTORS[sel]
    root,out=Path(a.repo[0]),Path(a.out[0])
    need(root.is_absolute() and root.is_dir() and root.resolve()==root,"canonical absolute root")
    need(out.is_absolute() and out.parent.is_dir() and out.parent==out.parent.resolve()
         and not os.path.lexists(out) and not out.is_relative_to(root),"isolated absent output")
    need(len(PINS)==22,"pin count")
    raw={path:pin(root,path,h) for path,h in PINS.items()}
    ibytes=sum(map(len,raw.values()))
    need(ibytes<=262144,"total input bytes")
    h=helper_functions(raw)
    q0,q2,n,w=read_inputs(raw,h)
    col=h["fold_column"](j)
    need(tuple((k,x) for k,x in enumerate(col) if x)==spec,"independent quartic fold disagreement")
    diff,first,second=(h[k] for k in ("difference","primary","independent"))
    v=diff(first(q0,n,spec),first(q2,w,spec))
    compare=diff(second(q0,n,col),second(q2,w,col))
    need(v==compare and len(v)==16 and OBS["scalar_products"]==LIMIT,"exact combined comparison/count")
    file=NS+M+"Combined"+label+"Data.lean"
    db=emit(label,j,v).encode()
    order=(sha(db)+"  "+PREFIX+file+"\n").encode()
    receipt={
        "status":"PASS","selector":sel,"radical_limb":j,"retained":N,
        "generator_sha256":sha(Path(__file__).read_bytes()),"input_pins":PINS,"pinned_input_bytes":ibytes,
        "caps":{"scalar_products":LIMIT,"scalar_bits":BITS,"packed_products":0,"exact_divisions":0},
        "observed":OBS,"data_sha256":sha(db),"order_sha256":sha(order),
        "scope":"only one left-z combined prefix from paid operands; no z^1 or new dot evaluation; no Lean",
    }
    rb=(json.dumps(receipt,sort_keys=True,indent=2)+"\n").encode()
    need(len(db)+len(order)+len(rb)<=16384,"output byte guard")
    out.mkdir()
    (out/file).write_bytes(db)
    (out/"ORDER.sha256").write_bytes(order)
    (out/"receipt.json").write_bytes(rb)
    print(f"PASS {sel} {LIMIT}/0/0 bits {OBS['scalar_bits']} data {sha(db)} receipt {sha(rb)}")


if __name__=="__main__":
    main()
