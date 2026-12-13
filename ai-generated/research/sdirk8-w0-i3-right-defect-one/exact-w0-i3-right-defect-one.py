#!/usr/bin/env python3
"""W=0 right short defect, one signed radical limb using the paid mass tape."""
import argparse
import ast
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re

PRE = "ai-generated/lean/RKCert/ReviewedNative/"
NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
MASS = "W0I3RightMass"
R1 = "ai-generated/research/sdirk8-w0-i3-right-mass-one/"
R3 = "ai-generated/research/sdirk8-w0-i3-right-mass-combined/"
LEX = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/"
C2 = LEX+"exact-w0-c2b.py"
LEFT = "ai-generated/research/sdirk8-w0-i3-middle-left-one/exact-w0-i3-middle-left-one.py"
SEL = "w0-right-defect-one"
PINS = {
    "ai-generated/lean/RKCert/ReviewedNative/GradedIntegralWord.lean": "43bb9d8aa1acd82ac84b689f9fe6d0731f27d77d26f546563d0b944f9da24b9e",
    "ai-generated/lean/RKCert/ReviewedNative/GradedTwoClockCofactors.lean": "0ea6255eafdc101cc822e339ba8ebbef91b8cbc2c5b3eb7dd906ece2796b42e3",
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPolyRootReplay.lean": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveCells.lean": "05cba956ce1ff46dd4d317ccb93c128cc783514d4eec19edd11e5f5944abdca7",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveCofactorScaling.lean": "01cffce57221904059587e1bcecfaca1e0fe8a8a9bae0e3ec352dbead25c9d11",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveExteriorPencil.lean": "1e314aece02ccdcaa8480bb784a5430d7fe290742ff17a61278fff0aa1715c85",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveHead.lean": "64add2b595def1b24cb66c1f7bb0ed2aa08aa4278e0034eee668c25061aed4a3",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveMiddle.lean": "6f6110fe09cd715c1f2e34de14ded169c4796e4beb46b37d3340b6e524558d7c",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectMarkedBridge.lean": "cdbf882c599228050992009282f190dff4bba5002bfe6e9cdb61dad916716822",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectPremix.lean": "18799b4f8e8be327ed32fe9c82222a6191aad5f86dcca149608f7f57fd2f7b26",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortDeck.lean": "d32cee5752e6085f5fa26540378bd40ce44e0b4a6af826fddfdd63669da057b8",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRightMassDefect.lean": "0d8b32b0905f622db01a7b1b505c4ee01b7f1023095a7157f80b6469522dbd06",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticJetLiteral.lean": "90f0382645f74390804ad3a45af35cfb3809493e68dbc3db3817ad6f33d1578e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticStrippedCentreData.lean": "f592b96f574b2e158a346fdb78a76d256e2d8fd2e3db453761d3d901533c19c2",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry.lean": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Cube.lean": "57a0aba3039ac37bb498cd180dc682f83534075b00ca0e8eeb7d27fff18c812b",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectMarkedFit.lean": "2c093e2347444434552bad042aa9a3148ccb7d18f875ca3c248ad68218b8236e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedChecked.lean": "bd4a542762cd7a16d2a6cde7d9ac3e6aea5ec0c78637d07d5b8a16b52f96e898",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedThreeData.lean": "14109a74abde58828507415cf2b030b859d8a5e7fd679c93e8099fc5d7b17256",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedTwoData.lean": "e6f9a2592dcc86e14a3d2472a699f6e4fb6802e45db79e18d00c2bf9d702b9c4",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedZeroData.lean": "74332ce7b5d4f88fc1380403780bc61b0af0413e669d858f37300186c3b5600d",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassOne.lean": "3270b6edabb1f4786d4fa80e3c8678bbeb594664e634be567e8774e5e8cdee04",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassOneChecked.lean": "55ab3cef9e17679cf09b513f95d1d3ccc5af9851aeba09d0d9079c637334c73f",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassOneData.lean": "624c59d2e5a244472ef63fee4ca0c0f34a85722fd5c66d16283a01b4c03f599b",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassWeights.lean": "e693da9ce2da90f5163f5db577933a8f090184310748bbdb1dc6d6b16aace9d8",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3ShortCut.lean": "d535936fb29ade84e4846749a2bc14947b6c351419615e06f9ec18a8908f34fa",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CommonTargetRead.lean": "74e4d3b5f78a2947f76d6a78d1cbb4a4b1a80ad5beab955c0205514270c74143",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DenominatorPalette.lean": "0774dc0de1ae5e2ba33636d6b2437fc255c51ef51d605e0d0693c9902cb9e8ac",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TargetPalette.lean": "6cd6be32ff46be1d05b634ab1ee2cfb303b7ea21ee629a3c50f5d6cabf42dc17",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TargetRead.lean": "76ec1f73ba102c08d9b9cb1e188574387d3c3d1b8359732aa14c44e9d429d610",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Square.lean": "b983537fc9cda416483885c30d87dd770fafc60e93f49af7fa4746c978f98f93",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0TapeInput.lean": "94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNormalizedColumns.lean": "dc6ca2af1868e29ae2d0e3edc6926434f39c90315ae49eed0a3a207fd7b83830",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveQ0Factor.lean": "e95abbc41e3f05854fdb911efea42de77dc48349b94f4903ca89883bbeb45283",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8RegularBilinearRows.lean": "18ce2a2d51cdcfc5399fc038c41ba8ee302307384b1b904807c83bdedf8faeda",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py": "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/receipt.json": "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4",
    "ai-generated/research/sdirk8-w0-i3-middle-left-one/exact-w0-i3-middle-left-one.py": "66e5a73310e5e82a13ef741f00757801dde1a07299f6f4caf6b7d2f66dd26816",
    "ai-generated/research/sdirk8-w0-i3-right-mass-combined/ORDER.sha256": "7e553afa56fa86be502794b86469466dba7eaee3675e86bd44573ba64b5564ad",
    "ai-generated/research/sdirk8-w0-i3-right-mass-combined/exact-w0-i3-right-mass-combined.py": "1bab50217d51d3cbc2f5d322ef0c5083eff300f82e7eb6dfbed45b2bc0c1e81e",
    "ai-generated/research/sdirk8-w0-i3-right-mass-combined/receipt.json": "259f0d94fd4a16b22cf313d49042c979347d5b29776b6d1519fe60baf1c4f17a",
    "ai-generated/research/sdirk8-w0-i3-right-mass-one/ORDER.sha256": "f6e3f5dc56c03dc072a339142e465d42f7c5a2dfbad82f4197b06ca94deae556",
    "ai-generated/research/sdirk8-w0-i3-right-mass-one/exact-w0-i3-right-mass-one.py": "41aaad26cfbe31c96efb8d923498b7975d484caba9d98dedb7c4ef5b64ee2293",
    "ai-generated/research/sdirk8-w0-i3-right-mass-one/receipt.json": "ec40b3b1c76377f18c739b190b10519e2817fddbc810678dcb26b5cb067ea376"
}
SHORT, EXTRA, RAW = 15, 16, 17
Z0 = (0,0,0,0)
CAPS = {"scalar_products":38000,"scalar_bits":1728,"exact_divisions":72,
        "packed_products":0,"raw_mark_states":30,"raw_front_states":12,
        "per_input_bytes":131072,"aggregate_input_bytes":524288,
        "data_bytes":16384,"output_bytes":32768}
OBS = {"scalar_products":0,"scalar_bits":0,"exact_divisions":0,
       "packed_products":0,"raw_mark_states":0,"raw_front_states":0}


def need(ok,msg):
    if not ok:
        raise SystemExit(msg)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def file(name):
    return PRE+NS+name+".lean"


def pin(root,name,digest):
    f=root/name
    need(f.is_file() and not f.is_symlink() and f.resolve()==f
         and f.stat().st_size<=CAPS["per_input_bytes"],"bad immutable input "+name)
    b=f.read_bytes()
    need(len(b)<=CAPS["per_input_bytes"] and sha(b)==digest,"source pin "+name)
    return b


def check(x):
    bits=abs(x).bit_length()
    need(bits<=CAPS["scalar_bits"],"coefficient register cap")
    OBS["scalar_bits"]=max(OBS["scalar_bits"],bits)
    return x


def mul(a,b):
    OBS["scalar_products"]+=1
    need(OBS["scalar_products"]<=CAPS["scalar_products"],"coefficient product cap")
    return check(a*b)


def div_exact(a,b):
    OBS["exact_divisions"]+=1
    need(b>0 and OBS["exact_divisions"]<=CAPS["exact_divisions"],"denominator guard")
    q,r=divmod(a,b)
    need(r==0,"non-exact original denominator")
    return check(q)


def lexical_and_independent(raw):
    h={"need":need,"check":check,"mul":mul,"div_exact":div_exact,"re":re}
    for name,defs in (
        (C2,("before","rows_of")),
        (LEFT,("children","pairs","mass_routes","quad")),
    ):
        t=ast.parse(raw[name],filename=name)
        keep=[e for e in t.body if isinstance(e,ast.FunctionDef) and e.name in defs]
        need(tuple(e.name for e in keep)==defs,"pinned helper order")
        # Only listed definitions load. No old main, fixture run, or empty colCross executes.
        exec(compile(ast.Module(body=keep,type_ignores=[]),name,"exec"),h)
    return h


def guard_proof_sources(raw,lean,src,before):
    pilot=json.loads(raw[R1+"receipt.json"])
    complete=json.loads(raw[R3+"receipt.json"])
    original=PINS[file(MASS+"OneData")]+"  "+file(MASS+"OneData")+"\n"
    tail="".join(PINS[file(MASS+"Combined"+s+"Data")]+"  "+file(MASS+"Combined"+s+"Data")+"\n"
                 for s in ("Zero","Two","Three"))
    need(raw[R1+"ORDER.sha256"]==original.encode("ascii")
         and raw[R3+"ORDER.sha256"]==tail.encode("ascii")
         and pilot["generator_sha256"]==PINS[R1+"exact-w0-i3-right-mass-one.py"]
         and (pilot["status"],pilot["selector"],pilot["retained"],pilot["radical_limb"],pilot["scale"])==
             ("PASS","w0-i3-right-mass-one",16,1,"13^30*D^6")
         and complete["generator_sha256"]==PINS[R3+"exact-w0-i3-right-mass-combined.py"]
         and complete["order_sha256"]==PINS[R3+"ORDER.sha256"]
         and (complete["status"],complete["independent_comparisons"])==("PASS",48)
         and [(v["limb"],v["retained"],v["path"],v["data_sha256"]) for v in complete["outputs"]]==[
             (j,16,file(MASS+"Combined"+s+"Data"),PINS[file(MASS+"Combined"+s+"Data")])
             for j,s in ((0,"Zero"),(2,"Two"),(3,"Three"))],"complete paid mass order/receipt")
    need("actual_quadratic_W0_I3_right_z_checked" in src(MASS+"CombinedChecked")
         and "quadraticW0I3RightMassOneRemainder" in src(MASS+"OneChecked")
         and pilot["input_pins"].get(LEFT)==PINS[LEFT] and pilot["input_pins"].get(C2)==PINS[C2]
         and json.loads(raw[LEX+"receipt.json"])["generator_sha256"]==PINS[C2],"physical mass or helper anchor")
    compact=lambda x:"".join(x.split())
    cells=compact(lean("SDIRK8CleanOpeningArchiveCells"))
    flow=compact(lean("GradedIntegralWord"))
    cofactor=compact(lean("SDIRK8CleanOpeningArchiveCofactorScaling"))
    rows=compact(lean("SDIRK8RegularBilinearRows"))
    two=compact(lean("GradedTwoClockCofactors"))
    fallback=compact(lean("SDIRK8CleanOpeningArchiveMiddle"))
    heads=compact(lean("SDIRK8CleanOpeningArchiveQ0Factor"))
    quarters=before(src("TimeCarry"),"def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
                   "def quadraticTapeCarryCheck")
    need("funij=>balancedArchiveFlowguv(((archiveClockSlotj)++(w++archiveClockSloti)).mapaffine)" in cells
         and "|0=>[none]|1=>[some0]" in cells
         and "3*u-2" in cells and "(1+2*u-u^2)*(2-u)" in cells
         and "|somex=>some⟨x,1⟩" in flow
         and "|some p::ws,j=>".replace(" ","") in flow
         and "funij=>ifi=1thenm2j-m1jelsemij" in rows
         and "letc:=archiveCofactorTableguvq[some0]" in cofactor
         and "lett:=archiveCofactorTableguvq[none]" in cofactor
         and "else⟨colCrosstc,colCrosstm⟩" in cofactor
         and "|false,true=>p.z*M01-p.x*M02" in fallback
         and "colCross(ta:TwoK):=tfalsefalse*afalsetrue-tfalsetrue*afalsefalse" in two,
         "strict/marked original column convention")
    need("2*g^2*v^2*(v-1)" in heads and "-2*g*v*(2*v-1)*(v-2)" in heads
         and "2*(v-1)^2*(v-2)" in heads
         and "![([8],[3]),([-2],[-2]),([-4],[2])]" in compact(src(MASS+"Weights"))
         and "a*rearClockgu i-(g*b)*rearHeadgu i".replace(" ","") in compact(src("I3RightDefectPremix"))
         and "(archiveCofactorTableXuvq[some0])" in compact(src("I3RightDefectMarkedBridge"))
         and "quadraticW0I3RightMassCheckedTape" in src("W0I3RightDefectMarkedFit")
         and quarters=="letc:=quadraticRawTapeProductpq![.minus(.minus(c0)(c4))(.coeff10(c6)),.minus(c1)(c5),"
                       ".plus(.plus(c2)(.coeff10(c4)))(.coeff99(c6)),.plus(c3)(.coeff10(c5))]",
         "head, frozen right defect premix, or quartic fold source")


def inputs(raw,h):
    lean=lambda name:raw[PRE+name+".lean"].decode("utf-8")
    src=lambda name:lean(NS+name)
    before,rows,children,pairs=(h[k] for k in ("before","rows_of","children","pairs"))
    guard_proof_sources(raw,lean,src,before)
    p=before(src(MASS+"OneData"),"def quadraticW0I3RightMassOneRemainder : ZP :=",
             "def quadraticW0I3RightMassOneHigh")
    need(p.startswith("[") and p.endswith("]"),"paid P z1 list")
    ps=p[1:-1].split(",")
    need(len(ps)==EXTRA and all(re.fullmatch(r"-?0x[0-9a-f]{1,204}",x) for x in ps),"paid P z1 digits")
    P=[check(int(x,16)) for x in ps]
    need(all(abs(x).bit_length()<=813 for x in P),"paid P z1 coefficient cap")
    pal0,pal1=src("W0R0DenominatorPalette"),src("W0R1TargetPalette")
    z=before(pal0,"def quadraticW0R0DenPalette : Fin 30→ℕ :=","def quadraticW0R0DenIndex")
    need(z.startswith("![") and z.endswith("]"),"original 13 palette")
    vals=z[2:-1].split(",")
    need(len(vals)==30 and all(re.fullmatch(r"0x[0-9a-f]{1,28}",x) for x in vals),"13 palette tokens")
    p13=[1]
    for val in vals:
        x=mul(p13[-1],13)
        need(x==int(val,16),"13 palette mismatch")
        p13.append(x)
    d=mul(4,p13[18])
    d2=mul(d,d)
    d3=mul(d2,d)
    text=src("W0TapeInput")
    need(d==449821627807829572516 and "def quadraticW0Den : ℕ := 4*13^18" in text
         and before(text,"def quadraticW0CentreTape : Fin 4→ℤ :=","def quadraticW0JetNumerator")==
              "lets:ℤ:=13^18![6*s,11*s,0,-s]","physical numerator/denominator source")
    jets=rows(before(src("JetLiteral"),"def quadraticJetLimbData : Fin 18 → Fin 4 → ℤ × ℕ :=",
                    "\nvariable {R :"),"!",18)
    paid=[[(mul(6,p13[18]),mul(11,p13[18]),0,-p13[18])]]
    for row in jets[:RAW-1]:
        paid[0].append(tuple(mul(x,div_exact(d,b)) for x,b in pairs(row)))
    need(len(paid[0])==RAW and all(abs(x).bit_length()<=289 for q in paid[0] for x in q),
         "true V1 width17 ingress")
    for name,digits in (("Square",103),("Cube",121)):
        body=before(src("W0"+name),f"def quadraticW0{name}Remainder : QuadraticTimeTapes :=",
                     f"def quadraticW0{name}Carry : QuadraticTimeTapes :=")
        take=[]
        for s in rows(body,"",4):
            tok=s.split(",")
            need(len(tok)==33 and all(re.fullmatch(rf"-?0x[0-9a-f]{{1,{digits}}}",v) for v in tok[:RAW]),
                 "true V2/V3 prepadded input")
            take.append([check(int(v,16)) for v in tok[:RAW]])
        paid.append(list(zip(*take)))
    need([len(v) for v in paid]==[RAW,RAW,RAW],"paid power list shape")

    branches=children(before(src("StrippedCentreData"),
        "def quadraticStrippedCentreQ : Fin 3 → Fin 30 → Fin 4 → ℤ × ℕ :=","\nend RKResearch"),3)
    r0,r1=(rows(branches[k],"!",30) for k in (0,1))
    need(pairs(r1[0])==[(0,1)]*4,"true q1 constant zero")
    qs=[]
    for k,pal,r,width,size in ((0,pal0,r0,RAW,30),(1,pal1,r1,EXTRA,29)):
        ix=rows(before(pal,f"def quadraticW0R{k}DenIndex : Fin {size}→Fin 4→Fin {size} :=",
                       f"def quadraticW0R{k}DenExponent"),"!",size)
        one=[]
        for i in range(width):
            tok=ix[i].split(",")
            need(len(tok)==4 and all(re.fullmatch(r"[0-9]{1,2}",c) for c in tok),"q index tokens")
            e=[int(x)+1 for x in tok]
            row=pairs(r[i+k])
            need(all(1<=n<=size and b==p13[n] for (_,b),n in zip(row,e)),"original q denominator mismatch")
            q=tuple(mul(y,p13[size-n]) for (y,_),n in zip(row,e))
            need(all(abs(x).bit_length()<=512 for x in q),"signed q coefficient bound")
            one.append(q)
        qs.append(one)
    need(OBS["exact_divisions"]==64,"V1 prefix exact division count")
    return P,paid,d,d2,d3,qs[0],[Z0]+scale(13,qs[1])


def zero(n):
    return [Z0]*n


def plus(a,b):
    need(len(a)==len(b),"vector add width")
    return [tuple(check(x+y) for x,y in zip(u,v)) for u,v in zip(a,b)]


def minus(a,b):
    need(len(a)==len(b),"vector subtract width")
    return [tuple(check(x-y) for x,y in zip(u,v)) for u,v in zip(a,b)]


def scale(k,a):
    return [tuple(mul(k,x) for x in b) for b in a]


def shift(a,k):
    need(0<=k<=len(a),"valid time shift")
    return [Z0]*k+a[:len(a)-k]


def linear(c,a):
    out=zero(len(a[0]))
    for k,p in zip(c,a):
        if k:
            out=plus(out,scale(k,p))
    return out


def heads(paid,d,d2,d3):
    p=[[(d3,0,0,0)]+[Z0]*(RAW-1),scale(d2,paid[0]),scale(d,paid[1]),paid[2]]
    return (linear((0,0,-2,2),p),linear((0,-4,10,-4),p),linear((-4,10,-8,2),p))


def affine(c,b,a):
    out=[]
    for u,v,w,x in a:
        om=(check(-v-x),check(-mul(9,u)-w),check(v+mul(9,x)),check(u+w))
        out.append(tuple(check(mul(c,j)+mul(b,k)) for j,k in zip((u,v,w,x),om)))
    return out


def primary_full(a,b):
    # Fixed small multiplication table, independent of the literal route's descending fold helper.
    need(len(a)==len(b)==EXTRA,"graded product window")
    t=[[0]*7 for _ in range(EXTRA)]
    for i,u in enumerate(a):
        for j,v in enumerate(b[:EXTRA-i]):
            for r,x in enumerate(u):
                for s,y in enumerate(v):
                    t[i+j][r+s]=check(t[i+j][r+s]+mul(x,y))
    folded=[]
    for x0,x1,x2,x3,x4,x5,x6 in t:
        ten6=mul(10,x6)
        even=mul(10,check(x4+ten6))
        folded.append((check(x0-x4-ten6),check(x1-x5),check(x2+even-x6),check(x3+mul(10,x5))))
    return folded


def primary_one(a,b):
    need(len(a)==len(b)==EXTRA,"graded selected product window")
    out=[]
    for j in range(EXTRA):
        c=0
        for k in range(j+1):
            a0,a1,a2,a3=a[k]
            b0,b1,b2,b3=b[j-k]
            c=check(c+mul(a0,b1)+mul(a1,b0)-mul(a2,b3)-mul(a3,b2))
        out.append(c)
    return out


def primary(a,q0,Q1,m):
    A,B,C=(p[:EXTRA] for p in a)
    h=[shift([tuple(-x for x in a) for a in A],3),shift(minus(A,B),2),shift(minus(B,C),1),C]
    T=[]; J=[]
    for j in range(4):
        t=zero(EXTRA)
        for i in range(4):
            t=plus(t,minus(scale(m[i+j+2],h[i]),shift(scale(m[i+j+1],h[i]),1)))
        T.append(t)
        J.append(plus(plus(scale(mul(-3,m[j+2]),shift(A,2)),
                           scale(mul(2,m[j+3]),shift(minus(A,B),1))),scale(m[j+4],minus(B,C))))
    # Fixed u=1+a with omega=2a, not a specialization of the varying v.
    hop=[(-8,-3,3),(10,5,2),(2,-4,1),(-4,2,0)]
    clk=[None,(8,3,2),(-4,-4,1),(-12,6,0)]
    head=[(8,3,2),(-2,-2,1),(-4,2,0),None]

    def dot(c,v):
        r=zero(EXTRA)
        for ident,t in zip(c,v):
            if ident is not None:
                x,y,n=ident
                r=plus(r,shift(affine(x,y,t),n))
        return r

    def mixed(v):
        return minus(primary_full(q0[:EXTRA],dot(clk,v)),primary_full(Q1[:EXTRA],dot(head,v)))

    x=primary_one(dot(hop,T),mixed(J))
    y=primary_one(dot(hop,J),mixed(T))
    return [check(l-r) for l,r in zip(x,y)]


def independent(a,q0,Q1,m,quad):
    # Original unreflected row zero. Use actual row0/columns 0,1,2;
    # front-slot word precedes the middle letter and the fixed rear hop.
    A,B,C=a
    hd=(shift(A,2),shift(B,1),C)
    fv=[linear(m[j+1:j+4],hd) for j in range(6)]

    @lru_cache(maxsize=192)
    def flow(w,j):
        need(0<=j and j+len(w)<=5,"original five-letter source bound")
        if not w:
            return fv[j]
        q=flow(w[1:],j+1)
        if w[0]=="m":
            OBS["raw_mark_states"]+=1
            need(OBS["raw_mark_states"]<=CAPS["raw_mark_states"],"exact marked-state cap")
            # affine (some 0) = some (0,1), not an empty or a hop.
            return scale(j+1,q)
        p=flow(w[1:],j)
        if w[0]=="h":
            return minus(q,shift(p,1))
        need(w[0]=="f","literal two-letter prefix")
        OBS["raw_front_states"]+=1
        need(OBS["raw_front_states"]<=CAPS["raw_front_states"],"exact front-state cap")
        # This artificial doubled prefix is paired with the doubled
        # second fixed-u coefficient, so a returned cell is 2 D^3 actual.
        return minus(scale(mul(2,j+1),q),shift(affine(4,1,p),1))

    def cell(letter,j):
        w=(("h",),("m",),())[j]+(letter,)+("h",)
        return minus(affine(2,3,flow(("h","f")+w,0)),affine(16,8,flow(("h","h")+w,0)))

    def table(letter):
        need(letter in ("h","m"),"strict/marked only")
        g,b,c=[cell(letter,j) for j in range(3)]
        return g,minus(quad(q0,b,RAW),quad(Q1,c,RAW))

    t0,t1=table("h")
    c0,c1=table("m")
    x=quad(t0,c1,RAW,only_one=True)
    y=quad(t1,c0,RAW,only_one=True)
    return [check(l-r) for l,r in zip(x,y)]


def witness(F,marked):
    return f"""module

public import RKCert.ReviewedNative.{NS}W0I3RightDefectMarkedFit

@[expose] public section

/-! One right defect candidate and the independently replayed original
marked columnCross, both at radical limb one. No physical proof. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0I3RightDefectOneRemainder : ZP :=
  [{",".join(map(hex,F))}]

def quadraticW0I3RightDefectOneMarkedRaw : ZP :=
  [{",".join(map(hex,marked))}]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    for f in ("repo","out","selector"):
        ap.add_argument("--"+f,action="append",required=True)
    a=ap.parse_args()
    need(len(a.repo)==len(a.out)==1 and a.selector==[SEL],"one fixed right defect selector")
    root,out=Path(a.repo[0]),Path(a.out[0])
    need(root.is_absolute() and root.is_dir() and root.resolve()==root,"canonical repository")
    need(out.is_absolute() and out.parent.is_dir() and out.parent.resolve()==out.parent
         and not os.path.lexists(out) and not out.is_relative_to(root),"isolated absent output")
    need(len(PINS)==44,"exact source pin count")
    raw={name:pin(root,name,digest) for name,digest in PINS.items()}
    ib=sum(len(x) for x in raw.values())
    need(ib<=CAPS["aggregate_input_bytes"],"total source byte cap")
    h=lexical_and_independent(raw)
    P,paid,d,d2,d3,q0,Q1=inputs(raw,h)
    m,mi=h["mass_routes"]()
    a=heads(paid,d,d2,d3)
    after_ingress=OBS["scalar_products"]
    need(after_ingress==1059,"ingress grade count")
    folded=primary(a,q0,Q1,m)
    need(len(folded)==EXTRA and folded[0]==0,"grade premix has leading X")
    F=folded[1:]
    mid=OBS["scalar_products"]
    need(mid-after_ingress==16008,"selected premixed product ledger")
    marked=independent(a,q0,Q1,mi,h["quad"])
    end=OBS["scalar_products"]
    rhs=[0]
    for j in range(EXTRA):
        correction=0 if j==0 else check(F[j-1]-mul(4,P[j-1]))
        rhs.append(mul(4,check(P[j]+correction)))
    need(len(F)==SHORT and len(marked)==RAW and len(rhs)==RAW and marked==rhs
         and marked[:2]==rhs[:2] and OBS["scalar_products"]==end+31
         and OBS["exact_divisions"]==72 and OBS["packed_products"]==0,
         "actual marked raw17 / paid mass / defect lift mismatch")
    name=NS+"W0I3RightDefectOneData.lean"
    data=witness(F,marked)
    order=(sha(data)+"  "+PRE+name+"\n").encode("ascii")
    receipt={
        "status":"PASS","selector":SEL,"generator_sha256":sha(Path(__file__).read_bytes()),
        "input_pins":PINS,"pinned_input_bytes":ib,"caps":CAPS,"observed":OBS,
        "radical_limb":1,"retained":SHORT,"premixed_extra_X":EXTRA,"actual_marked_raw_window":RAW,
        "marked_word":"[some 0] after true strict [none]; never empty",
        "actual_power_slots":[17,17,17],"actual_q_slots":[17,16],"paid_mass_slots":16,
        "required_relation":"4*S*rawMarked = 4*X*(1-4*X)*paidP + 4*X^2*F mod X^17",
        "ledger":{"ingress":after_ingress,"premix":mid-after_ingress,"marked":end-mid,"lift_compare":31},
        "data_sha256":sha(data),"order_sha256":sha(order),
        "scope":"one right defect and its original marked j1 raw check, no other output/component or Lean",
    }
    rb=(json.dumps(receipt,sort_keys=True,indent=2)+"\n").encode("utf-8")
    need(len(data)<=CAPS["data_bytes"] and len(data)+len(order)+len(rb)<=CAPS["output_bytes"],"output byte guard")
    out.mkdir()
    (out/name).write_bytes(data)
    (out/"ORDER.sha256").write_bytes(order)
    (out/"receipt.json").write_bytes(rb)
    print(f"PASS {SEL} {OBS['scalar_products']}/0/72 bits {OBS['scalar_bits']} data {sha(data)} receipt {sha(rb)}")


if __name__=="__main__":
    main()
