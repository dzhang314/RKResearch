#!/usr/bin/env python3
"""Exactly the three unpaid W=0 short right mass output prefixes."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import re

PRE = "ai-generated/lean/RKCert/ReviewedNative/"
NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
HEAD = "W0I3RightMass"
PILOT = "ai-generated/research/sdirk8-w0-i3-right-mass-one/"
LEX = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/"
C2 = LEX+"exact-w0-c2b.py"
LEFT = "ai-generated/research/sdirk8-w0-i3-middle-left-one/exact-w0-i3-middle-left-one.py"
SELECTOR = "w0-right-mass-zero-two-three"
PINS = {
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPolyPacking.lean": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPolyRootReplay.lean": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticStrippedCentreData.lean": "f592b96f574b2e158a346fdb78a76d256e2d8fd2e3db453761d3d901533c19c2",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry.lean": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassIngress.lean": "ed9842d830ac659816523701304358f63c19fa35c558626ae6075f96874bf38a",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedTailRead.lean": "e5bdb200a145b0ba9202d998a3ddbc7d010e80f98c52e0cbe043c947003bb341",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassDotFitChecked.lean": "262e7d9661bab8dd76d892473332602d2a9dc7d52a8eb9b80d684ce799eb166c",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassOne.lean": "3270b6edabb1f4786d4fa80e3c8678bbeb594664e634be567e8774e5e8cdee04",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassOneChecked.lean": "55ab3cef9e17679cf09b513f95d1d3ccc5af9851aeba09d0d9079c637334c73f",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassOneData.lean": "624c59d2e5a244472ef63fee4ca0c0f34a85722fd5c66d16283a01b4c03f599b",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassSelectedRead.lean": "84a41c6d925c4e111873b53a7c5f3d0ca4764cc02b62833e79bd20496f2d4f92",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CommonTargetRead.lean": "74e4d3b5f78a2947f76d6a78d1cbb4a4b1a80ad5beab955c0205514270c74143",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DenominatorPalette.lean": "0774dc0de1ae5e2ba33636d6b2437fc255c51ef51d605e0d0693c9902cb9e8ac",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossOne.lean": "dc43fb2222ea8d476545eab6d012089a078f4a4864e67b4b7028a015ad72bb63",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TargetPalette.lean": "6cd6be32ff46be1d05b634ab1ee2cfb303b7ea21ee629a3c50f5d6cabf42dc17",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TargetRead.lean": "76ec1f73ba102c08d9b9cb1e188574387d3c3d1b8359732aa14c44e9d429d610",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py": "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/receipt.json": "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4",
    "ai-generated/research/sdirk8-w0-i3-middle-left-one/exact-w0-i3-middle-left-one.py": "66e5a73310e5e82a13ef741f00757801dde1a07299f6f4caf6b7d2f66dd26816",
    "ai-generated/research/sdirk8-w0-i3-right-mass-one/ORDER.sha256": "f6e3f5dc56c03dc072a339142e465d42f7c5a2dfbad82f4197b06ca94deae556",
    "ai-generated/research/sdirk8-w0-i3-right-mass-one/exact-w0-i3-right-mass-one.py": "41aaad26cfbe31c96efb8d923498b7975d484caba9d98dedb7c4ef5b64ee2293",
    "ai-generated/research/sdirk8-w0-i3-right-mass-one/receipt.json": "ec40b3b1c76377f18c739b190b10519e2817fddbc810678dcb26b5cb067ea376"
}
COMPONENT = ((0,"Zero"),(2,"Two"),(3,"Three"))
FOLD = {0:((0,1),(4,-1),(6,-10)),2:((2,1),(4,10),(6,99)),3:((3,1),(5,10))}
N, BITS, LIMIT = 16, 1344, 7070
CAPS = {"scalar_products":LIMIT,"scalar_bits":BITS,"packed_products":0,"exact_divisions":0,
        "per_input_bytes":131072,"aggregate_input_bytes":262144,
        "per_data_bytes":8192,"aggregate_output_bytes":32768}
OBS = {"scalar_products":0,"scalar_bits":0,"packed_products":0,"exact_divisions":0}


def need(ok,msg):
    if not ok:
        raise SystemExit(msg)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def path(name):
    return PRE+NS+name+".lean"


def pin(root,name,want):
    f=root/name
    need(f.is_file() and not f.is_symlink() and f.resolve()==f
         and f.stat().st_size<=CAPS["per_input_bytes"],"bad immutable input "+name)
    b=f.read_bytes()
    need(len(b)<=CAPS["per_input_bytes"] and sha(b)==want,"input SHA mismatch "+name)
    return b


def guard(x):
    width=abs(x).bit_length()
    need(width<=BITS,"signed register cap")
    OBS["scalar_bits"]=max(OBS["scalar_bits"],width)
    return x


def mul(x,y):
    OBS["scalar_products"]+=1
    need(OBS["scalar_products"]<=LIMIT,"fused product cap")
    return guard(x*y)


def lexical(raw):
    h={"need":need,"check":guard,"re":re}
    for name,want in ((C2,("before","rows_of")),(LEFT,("children","pairs"))):
        t=ast.parse(raw[name],filename=name)
        selected=[n for n in t.body if isinstance(n,ast.FunctionDef) and n.name in want]
        need(tuple(n.name for n in selected)==want,"pinned lexical selector drift")
        # Only the four lexical definitions are loaded: neither old main is evaluated.
        exec(compile(ast.Module(body=selected,type_ignores=[]),name,"exec"),h)
    return h["before"],h["rows_of"],h["children"],h["pairs"]


def guard_stock(raw,source,before):
    old=json.loads(raw[PILOT+"receipt.json"])
    need(old["status"]=="PASS" and old["selector"]=="w0-i3-right-mass-one"
         and old["generator_sha256"]==PINS[PILOT+"exact-w0-i3-right-mass-one.py"]
         and (old["retained"],old["high"],old["radical_limb"],old["radix_bits"])==(16,15,1,1344)
         and old["scale"]=="13^30*D^6" and len(old["input_pins"])==39
         and old["independent_raw_zero_slots"]==1 and old["independent_raw_scaled_head_matches"]==16
         and old["observed"]=={"scalar_products":36287,"scalar_bits":813,"packed_products":297,
                               "packed_bits":41132,"exact_divisions":72},"right mass operand receipt drift")
    data=path(HEAD+"OneData")
    need(raw[PILOT+"ORDER.sha256"]==(PINS[data]+"  "+data+"\n").encode("ascii"),"exact right operand ORDER")
    need(json.loads(raw[LEX+"receipt.json"])["generator_sha256"]==PINS[C2]
         and all(old["input_pins"].get(f)==PINS[f] for f in
                 (C2,LEFT,path("StrippedCentreData"),path("W0R0DenominatorPalette"),
                  path("W0R1TargetPalette"),path("W0R0CommonTargetRead"),path("W0R1TargetRead"),
                  path(HEAD+"One"),path("TimeCarry"))),"pinned input provenance")
    compact=lambda text:"".join(text.split())
    r=compact(source(HEAD+"One"))
    s=compact(source(HEAD+"SelectedRead"))
    d=compact(source(HEAD+"DotFitChecked"))
    t=compact(source(HEAD+"CombinedTailRead"))
    ingress=compact(source("W0I3MiddleLeftMassIngress"))
    need("defquadraticW0I3LeftMassQ0Tape:QuadraticTimeTapes:=quadraticTapePrefix16quadraticW0R0SmallTape" in ingress
         and "defquadraticW0I3RightMassQ1Tape:QuadraticTimeTapes:=quadraticTapePrefix16quadraticW0R1SmallTape" in r,
         "time cut or actual q basis drift")
    expr=before(source(HEAD+"One"),
       "def quadraticW0I3RightMassExpr (N Wt : QuadraticTimeTapes) (j : Fin 4) : Expr :=",
       "def quadraticW0I3RightMassOneCheck")
    need(expr==".minus(quadraticTapeProductExprquadraticW0I3LeftMassQ0TapeNj)"
               "(.coeff13(quadraticTapeProductExprquadraticW0I3RightMassQ1TapeWtj))"
         and "quadraticW0I3RightMassExprquadraticW0I3RightMassNquadraticW0I3RightMassWj" in s
         and "actual_quadratic_W0_I3_right_mass_dots_checked" in d
         and "(quadraticW0I3RightMassOutputExprj)).take16=r" in t,
         "stock output, sign, scale, or remaining prefix drift")
    read0=compact(source("W0R0CommonTargetRead"))
    read1=compact(source("W0R1TargetRead"))
    need("(quadraticStrippedCentreQ0ik).1*(13:ℤ)^(30-quadraticW0R0DenExponentik)" in read0
         and "(quadraticStrippedCentreQ1i.succk).1*(13:ℤ)^(29-quadraticW0R1DenExponentik)" in read1,
         "q numerator transform drift")
    fold=before(source("TimeCarry"),
        "def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
        "def quadraticTapeCarryCheck")
    need(fold=="letc:=quadraticRawTapeProductpq![.minus(.minus(c0)(c4))(.coeff10(c6)),.minus(c1)(c5),"
               ".plus(.plus(c2)(.coeff10(c4)))(.coeff99(c6)),.plus(c3)(.coeff10(c5))]","quartic fold drift")


def read_inputs(raw):
    source=lambda name:raw[path(name)].decode("utf-8")
    before,rows,children,pairs=lexical(raw)
    guard_stock(raw,source,before)
    data=source(HEAD+"OneData")
    arms=[]
    for arm,stop in (("N","W :"),("W","OneBase :")):
        p=before(data,
            f"def quadraticW0I3RightMass{arm} : QuadraticTimeTapes :=",
            f"def quadraticW0I3RightMass{stop}")
        a=[]
        for w in rows(p,"",4):
            tok=w.split(",")
            need(len(tok)==N and all(re.fullmatch(r"-?0x[0-9a-f]{1,196}",x) for x in tok),
                 "paid operand width or signed token")
            limb=[guard(int(x,16)) for x in tok]
            need(all(abs(x).bit_length()<=784 for x in limb),"paid operand bit bound")
            a.append(limb)
        arms.append(a)

    branches=children(before(source("StrippedCentreData"),
        "def quadraticStrippedCentreQ : Fin 3 → Fin 30 → Fin 4 → ℤ × ℕ :=","\nend RKResearch"),3)
    raw0,raw1=(rows(branches[k],"!",30) for k in (0,1))
    need(pairs(raw1[0])==[(0,1)]*4,"missing actual q1 opening zero")
    pal0,pal1=source("W0R0DenominatorPalette"),source("W0R1TargetPalette")
    dz=before(pal0,"def quadraticW0R0DenPalette : Fin 30→ℕ :=","def quadraticW0R0DenIndex")
    need(dz.startswith("![") and dz.endswith("]"),"exact denominator palette frame")
    vals=dz[2:-1].split(",")
    need(len(vals)==30 and all(re.fullmatch(r"0x[0-9a-f]{1,28}",x) for x in vals),"palette token bound")
    p13=[1]
    for x in vals:
        y=mul(p13[-1],13)
        need(int(x,16)==y,"denominator ladder mismatch")
        p13.append(y)
    q=[]
    for k,pal,coeffs,size,off in ((0,pal0,raw0,30,0),(1,pal1,raw1,29,1)):
        idx=rows(before(pal,f"def quadraticW0R{k}DenIndex : Fin {size}→Fin 4→Fin {size} :=",
                          f"def quadraticW0R{k}DenExponent"),"!",size)
        a=[[] for _ in range(4)]
        for i in range(N):
            tok=idx[i].split(",")
            need(len(tok)==4 and all(re.fullmatch(r"[0-9]{1,2}",x) for x in tok),"q denominator index token")
            e=[int(x)+1 for x in tok]
            inp=pairs(coeffs[i+off])
            need(all(1<=y<=size and den==p13[y] for (_,den),y in zip(inp,e)),"q denominator mismatch")
            for j,((num,_),y) in enumerate(zip(inp,e)):
                value=mul(num,p13[size-y])
                need(abs(value).bit_length()<=512,"q coefficient bit bound")
                a[j].append(value)
        q.append(a)
    need(OBS["scalar_products"]==158,"exact q ingress cost")
    return q[0],q[1],arms[0],arms[1]


def primary(a,b):
    raw={}
    for k in (0,2,3,4,5,6):
        w=[0]*N
        for i in range(4):
            j=k-i
            if 0<=j<4:
                for r,x in enumerate(a[i]):
                    for s,y in enumerate(b[j][:N-r]):
                        w[r+s]=guard(w[r+s]+mul(x,y))
        raw[k]=w
    picked={}
    for j,_ in COMPONENT:
        w=[0]*N
        for k,c in FOLD[j]:
            for r,x in enumerate(raw[k]):
                y=x if c==1 else -x if c==-1 else mul(c,x)
                w[r]=guard(w[r]+y)
        picked[j]=w
    return picked


def add(a,b):
    return [guard(x+y) for x,y in zip(a,b)]


def sub(a,b):
    return [guard(x-y) for x,y in zip(a,b)]


def scale(k,a):
    return [mul(k,x) for x in a]


def diagonal(a,b):
    # Time-output first. This path never forms the raw radical columns.
    ans=[]
    for k in range(N):
        c=0
        for t in range(k,-1,-1):
            c=guard(c+mul(b[t],a[k-t]))
        ans.append(c)
    return ans


def short_pair(a,b,c,d):
    lo=diagonal(a,c)
    hi=diagonal(b,d)
    mid=sub(sub(diagonal(add(a,b),add(c,d)),lo),hi)
    return lo,mid,hi


def parity(a,b):
    # Put s=z^2, evaluate (Ae*Be)+s*(Ao*Bo) under s^2=10s-1.
    a0,a1,a2,a3=a
    b0,b1,b2,b3=b
    e0,e1,e2=short_pair(a0,a2,b0,b2)
    o0,o1,o2=short_pair(a1,a3,b1,b3)
    r0=sub(sub(sub(e0,e2),o1),scale(10,o2))
    # The s^3 contribution uses nested s^2 reduction, not a literal 99.
    r2=sub(add(add(e1,o0),scale(10,add(add(e2,o1),scale(10,o2)))),o2)
    # Coefficient of s in Ae*Bo+Ao*Be: fold the second argument first.
    even_odd=add(diagonal(a0,b3),diagonal(a2,add(b1,scale(10,b3))))
    odd_even=add(diagonal(a1,b2),diagonal(a3,add(b0,scale(10,b2))))
    return {0:r0,2:r2,3:add(even_odd,odd_even)}


def arms(n,w):
    return {j:sub(n[j],scale(13,w[j])) for j,_ in COMPONENT}


def data_file(name,j,vals):
    return f"""module

public import RKCert.ReviewedNative.{NS}{HEAD}OneData

@[expose] public section

/-! One remaining right mass output prefix, with sixteen coefficients
at radical limb {j}. No dot operand or earlier result is repeated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0I3RightMassCombined{name}Remainder : ZP :=
  [{",".join(map(hex,vals))}]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    for flag in ("repo","out","selector"):
        ap.add_argument("--"+flag,action="append",required=True)
    a=ap.parse_args()
    need(len(a.repo)==len(a.out)==1 and a.selector==[SELECTOR],"one fixed fused selector only")
    root,out=Path(a.repo[0]),Path(a.out[0])
    need(root.is_absolute() and root.is_dir() and root.resolve()==root,"canonical absolute checkout")
    need(out.is_absolute() and out.parent.is_dir() and out.parent.resolve()==out.parent
         and not out.is_relative_to(root) and not os.path.lexists(out),"isolated absent output")
    need(len(PINS)==22,"exact input pin count")
    raw={name:pin(root,name,d) for name,d in PINS.items()}
    count=sum(len(b) for b in raw.values())
    need(count<=CAPS["aggregate_input_bytes"],"aggregate input bytes")
    q0,q1,n,w=read_inputs(raw)
    primary_result=arms(primary(q0,n),primary(q1,w))
    need(OBS["scalar_products"]==4142,"primary product ledger")
    second=arms(parity(q0,n),parity(q1,w))
    need(OBS["scalar_products"]==LIMIT and OBS["packed_products"]==OBS["exact_divisions"]==0
         and primary_result==second and all(len(primary_result[j])==N for j,_ in COMPONENT),
         "fused independent coefficient or count mismatch")
    data={}
    order=[]
    rows=[]
    for j,label in COMPONENT:
        f=NS+HEAD+"Combined"+label+"Data.lean"
        b=data_file(label,j,primary_result[j])
        need(len(b)<=CAPS["per_data_bytes"],"data module byte bound")
        data[f]=b
        file=PRE+f
        digest=sha(b)
        order.append(digest+"  "+file+"\n")
        rows.append({"limb":j,"retained":N,"path":file,"data_sha256":digest})
    ob="".join(order).encode("ascii")
    receipt={
        "status":"PASS","selector":SELECTOR,"generator_sha256":sha(Path(__file__).read_bytes()),
        "input_pins":PINS,"pinned_input_bytes":count,"caps":CAPS,"observed":OBS,
        "ledger":{"q_ingress":158,"primary":3984,"independent":2928},
        "raw_radical_columns":[0,2,3,4,5,6],"independent_comparisons":48,
        "outputs":rows,"order_sha256":sha(ob),
        "scope":"three right mass output prefixes from paid operands; no z^1, new dot, defect, or Lean",
    }
    rb=(json.dumps(receipt,sort_keys=True,indent=2)+"\n").encode("utf-8")
    need(sum(len(b) for b in data.values())+len(ob)+len(rb)<=CAPS["aggregate_output_bytes"],
         "aggregate output byte cap")
    out.mkdir()
    for f,b in data.items():
        (out/f).write_bytes(b)
    (out/"ORDER.sha256").write_bytes(ob)
    (out/"receipt.json").write_bytes(rb)
    print(f"PASS {SELECTOR} {OBS['scalar_products']}/0/0 bits {OBS['scalar_bits']}"
          f" ORDER {sha(ob)} receipt {sha(rb)}")


if __name__=="__main__":
    main()
