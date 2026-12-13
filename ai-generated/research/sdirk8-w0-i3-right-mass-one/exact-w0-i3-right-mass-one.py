#!/usr/bin/env python3
"""First W=0 right short z fixture, radical limb 1 only.

Primary: the transposed mass bank, fixed rear 1+a and varying V.
Independent: original columnCross strict versus empty, with exact
17-slot ingress, no clean assumption on V and no zero padding.
"""
import argparse
import ast
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
MODULE = NS+"W0I3RightMassOneData"
SELECTOR = "w0-i3-right-mass-one"
OLD = "ai-generated/research/sdirk8-w0-i3-middle-left-one/"
LEX = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/"
X = OLD+"exact-w0-i3-middle-left-one.py"
PARSER = LEX+"exact-w0-c2b.py"
PINS = {
    "ai-generated/lean/RKCert/ReviewedNative/GradedIntegralWord.lean": "43bb9d8aa1acd82ac84b689f9fe6d0731f27d77d26f546563d0b944f9da24b9e",
    "ai-generated/lean/RKCert/ReviewedNative/GradedTwoClockCofactors.lean": "0ea6255eafdc101cc822e339ba8ebbef91b8cbc2c5b3eb7dd906ece2796b42e3",
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPackedExprEquality.lean": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPolyPacking.lean": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPolyRootReplay.lean": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveCells.lean": "05cba956ce1ff46dd4d317ccb93c128cc783514d4eec19edd11e5f5944abdca7",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveCofactorScaling.lean": "01cffce57221904059587e1bcecfaca1e0fe8a8a9bae0e3ec352dbead25c9d11",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveHead.lean": "64add2b595def1b24cb66c1f7bb0ed2aa08aa4278e0034eee668c25061aed4a3",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveMiddle.lean": "6f6110fe09cd715c1f2e34de14ded169c4796e4beb46b37d3340b6e524558d7c",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftFactor.lean": "4a9bde6e7f5b007e9f95148994e1e83c0424ad8e92699a372745e6fe97cfe8c4",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftMap.lean": "4b1b43cd1e77467a1e13701611ebc783c06db27496a44c430586f013bc46baa0",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftMass.lean": "142341671d011caa82326fc8a9137d93b3174a7230f6d7c9c22c63303e0168f4",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightFrontDotRead.lean": "7d4ecb5be55e00879e38d1744b636dfb796f0196e1362f0a69ad873cb1ee08d4",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightFrontPairBank.lean": "46ce95d50a8425edb8ed0eee802052a90b882e077ac09ed7d97fa3f38abf5b79",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRightMassDefect.lean": "0d8b32b0905f622db01a7b1b505c4ee01b7f1023095a7157f80b6469522dbd06",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRightSwap.lean": "ac557dfad8724faefe901bded6a21c2900112c35927713b34bda8c16584cb25c",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticJetLiteral.lean": "90f0382645f74390804ad3a45af35cfb3809493e68dbc3db3817ad6f33d1578e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticSharedExteriorPowers.lean": "5d870a8f3b73908c57993503d1e7a93b72bc5f8a852517329ec2a8d86ffc914f",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticStrippedCentreData.lean": "f592b96f574b2e158a346fdb78a76d256e2d8fd2e3db453761d3d901533c19c2",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry.lean": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Cube.lean": "57a0aba3039ac37bb498cd180dc682f83534075b00ca0e8eeb7d27fff18c812b",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightCoreIngress.lean": "1bce2b265cfcd77cbd0a48979332f2a8ed09bc073970276cbcf780ca656a63ac",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassOne.lean": "3270b6edabb1f4786d4fa80e3c8678bbeb594664e634be567e8774e5e8cdee04",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassWeights.lean": "e693da9ce2da90f5163f5db577933a8f090184310748bbdb1dc6d6b16aace9d8",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0PaidBank.lean": "56ea9243a3a9735f791fa67da6b50f77cc105e4bc7ba4684d360d9265b5e243e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power4.lean": "68927236590d83503b5d31523800c210d6bda96444da7472423fe2a09bbdc8cd",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power5.lean": "3e7641675adb43e7c0de73929c2e21f269cc24d181bc9fcb985a41e5050ffaa2",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power6.lean": "35fe21de17849896179610a7c3d00ced1b311b7c0f205cde74c3a30fd1640f22",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CommonTargetRead.lean": "74e4d3b5f78a2947f76d6a78d1cbb4a4b1a80ad5beab955c0205514270c74143",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DenominatorPalette.lean": "0774dc0de1ae5e2ba33636d6b2437fc255c51ef51d605e0d0693c9902cb9e8ac",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TargetPalette.lean": "6cd6be32ff46be1d05b634ab1ee2cfb303b7ea21ee629a3c50f5d6cabf42dc17",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TargetRead.lean": "76ec1f73ba102c08d9b9cb1e188574387d3c3d1b8359732aa14c44e9d429d610",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Square.lean": "b983537fc9cda416483885c30d87dd770fafc60e93f49af7fa4746c978f98f93",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0TapeInput.lean": "94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8RegularBilinearRows.lean": "18ce2a2d51cdcfc5399fc038c41ba8ee302307384b1b904807c83bdedf8faeda",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py": "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9",
    "ai-generated/research/sdirk8-w0-c2b-native-coordinate/receipt.json": "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4",
    "ai-generated/research/sdirk8-w0-i3-middle-left-one/exact-w0-i3-middle-left-one.py": "66e5a73310e5e82a13ef741f00757801dde1a07299f6f4caf6b7d2f66dd26816",
    "ai-generated/research/sdirk8-w0-i3-middle-left-one/receipt.json": "d26f2028954cedb9889f25b074aca01a1c6a47dd5102c30b269820342c0f7e74"
}
CAPS = {
    "file_bytes":131072, "input_bytes":524288, "output_bytes":65536,
    "scalar_products":38000, "scalar_bits":1728, "exact_divisions":72,
    "packed_products":297, "packed_bits":43008,
}
OBS = {"scalar_products":0,"scalar_bits":0,"exact_divisions":0,"packed_products":0,"packed_bits":0}
N,RAW,IND,RADIX_BITS = 16,31,17,1344
BASE = 1 << RADIX_BITS
D_EXPECTED = 449821627807829572516
COLUMNS = ((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))
FEATURES = ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))
SHIFTS = (4,3,2,2,1,0)
FOLD_ONE = ((0,1,1),(1,0,1),(2,3,-1),(3,2,-1))
Z0 = (0,0,0,0)
OMEGA = (0,-9,0,1)
PRIMARY = 14672


def need(ok,msg):
    if not ok:
        raise SystemExit(msg)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def pin(root,f,d):
    p=root/f
    need(p.is_file() and not p.is_symlink() and p.stat().st_size<=CAPS["file_bytes"],"immutable input "+f)
    b=p.read_bytes()
    need(len(b)<=CAPS["file_bytes"] and sha(b)==d,"source pin "+f)
    return b


def helpers(raw):
    h={k:globals()[k] for k in ("CAPS","OBS","N","RAW","RADIX_BITS","BASE","FOLD_ONE","Z0","need","re")}
    lex=ast.parse(raw[PARSER],filename=PARSER)
    txt=ast.parse(raw[X],filename=X)
    for file,tree,names in (
        (PARSER,lex,("before","rows_of")),
        (X,txt,("check","mul","total","div_exact","powers","children","pairs","mass_routes",
                "pplus","pminus","ps","sh","lin","omega","weighted_dot","primary_one","quad",
                "pack","zmajor","pack_check","fmt","tape")),
    ):
        defs=[x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name in names]
        need(tuple(x.name for x in defs)==names,"literal helper schema")
        exec(compile(ast.Module(body=defs,type_ignores=[]),file,"exec"),h)
    v=[ast.literal_eval(x.value) for x in lex.body if isinstance(x,ast.Assign)
       and len(x.targets)==1 and isinstance(x.targets[0],ast.Name) and x.targets[0].id=="POWER_SPEC"]
    need(len(v)==1 and tuple(x[0] for x in v[0])==("Square","Cube","Power4","Power5","Power6"),
         "canonical paid inventory")
    return h,v[0]


def input_tapes(s,h,spec,p13,d):
    before,rows,pairs,children,mul,div,check=(h[k] for k in (
        "before","rows_of","pairs","children","mul","div_exact","check"))
    need(re.findall(r"^def quadraticW0Den : ℕ := (.+)$",s("W0TapeInput"),re.M)==["4*13^18"]
         and d==D_EXPECTED and d.bit_length()<=69,"fixed paid input denominator")
    need(before(s("W0TapeInput"),"def quadraticW0CentreTape : Fin 4→ℤ :=","def quadraticW0JetNumerator")==
         "lets:ℤ:=13^18![6*s,11*s,0,-s]","actual original centre atom")
    jets=rows(before(s("JetLiteral"),"def quadraticJetLimbData : Fin 18 → Fin 4 → ℤ × ℕ :=",
                     "\nvariable {R :"),"!",18)
    # Actual P1 coefficient 16 is read, not imputed by zero.
    paid=[[(mul(6,p13[18]),mul(11,p13[18]),0,-p13[18])]]
    for row in jets[:16]:
        paid[0].append(tuple(mul(x,div(d,b)) for x,b in pairs(row)))
    need(len(paid[0])==17 and all(abs(x).bit_length()<=289 for c in paid[0] for x in c),
         "actual 17-slot P1 bounds")
    for j,(name,digits,pinned) in enumerate(spec):
        width=17 if j<2 else 16
        need(PINS[PREFIX+NS+"W0"+name+".lean"]==pinned,"paid power unsafe pin")
        body=before(s("W0"+name),f"def quadraticW0{name}Remainder : QuadraticTimeTapes :=",
                    f"def quadraticW0{name}Carry : QuadraticTimeTapes :=")
        rr=[]
        for limb in rows(body,"",4):
            tok=limb.split(",")
            need(len(tok)==33 and all(re.fullmatch(rf"-?0x[0-9a-f]{{1,{digits}}}",x) for x in tok[:width]),
                 "actual power prefix lexical window")
            rr.append([check(int(x,16)) for x in tok[:width]])
        paid.append(list(zip(*rr)))
    need([len(x) for x in paid]==[17,17,17,16,16,16],"exact two-window paid ingress")
    need(before(s("W0PaidBank"),"def quadraticW0PaidRemainders : Fin 6→QuadraticTimeTapes :=",
                "noncomputable def quadraticW0PaidPowerBank")==
         "![quadraticW0Tape,quadraticW0SquareRemainder,quadraticW0CubeRemainder,"
         "quadraticW0Power4Remainder,quadraticW0Power5Remainder,quadraticW0Power6Remainder]","paid bank order")
    branches=children(before(s("StrippedCentreData"),
        "def quadraticStrippedCentreQ : Fin 3 → Fin 30 → Fin 4 → ℤ × ℕ :=","\nend RKResearch"),3)
    palette0,palette1=s("W0R0DenominatorPalette"),s("W0R1TargetPalette")
    qrows=[rows(branches[k],"!",30) for k in (0,1)]
    need(pairs(qrows[1][0])==[(0,1)]*4,"structural q1 shift")
    den=before(palette0,"def quadraticW0R0DenPalette : Fin 30→ℕ :=","def quadraticW0R0DenIndex")
    need(den.startswith("![") and den.endswith("]"),"original denominator palette shape")
    tok=den[2:-1].split(",")
    need(len(tok)==30 and all(re.fullmatch(r"0x[0-9a-f]{1,28}",x) for x in tok)
         and [int(x,16) for x in tok]==p13[1:],"original denominator ladder")
    v=[]
    for j,pal,raw,width,size in ((0,palette0,qrows[0],17,30),(1,palette1,qrows[1],16,29)):
        ix=rows(before(pal,f"def quadraticW0R{j}DenIndex : Fin {size}→Fin 4→Fin {size} :=",
                       f"def quadraticW0R{j}DenExponent"),"!",size)
        tape=[]
        for i in range(width):
            tok=ix[i].split(",")
            need(len(tok)==4 and all(re.fullmatch(r"[0-9]{1,2}",x) for x in tok),"denominator index shape")
            ex=[int(x)+1 for x in tok]
            ns=pairs(raw[i+j])
            need(all(1<=e<=size and b==p13[e] for (_,b),e in zip(ns,ex)),"actual q denominator mismatch")
            z=tuple(mul(x,p13[size-e]) for (x,_),e in zip(ns,ex))
            need(all(abs(x).bit_length()<=512 for x in z),"q coefficient cap")
            tape.append(z)
        v.append(tape)
    return paid,v[0],v[1]


def stock_codes(s,h):
    before,rows=h["before"],h["rows_of"]
    cs=rows(before(s("I3RightFrontDotRead"),
         "def quadraticI3RightSharedPairCode : Fin 6→List (ℤ×Fin 7) :=",
         "variable {R : Type*}"),"",6)
    lengths=(3,4,5,5,6,7)
    code=[]
    for r,n in zip(cs,lengths):
        m=re.findall(r"\((-?[0-9]{1,3}),([0-6])\)",r)
        need(len(m)==n and r==",".join(f"({a},{b})" for a,b in m),"positive pair stencil tokens")
        v=tuple((int(a),int(b)) for a,b in m)
        need(all(0<abs(a)<=176 for a,_ in v) and tuple(b for _,b in v)==tuple(range(6,6-n,-1)),
             "positive pair stencil support")
        code.append(v)
    p="".join(s("W0I3RightMassOne").split())
    w="".join(s("W0I3RightMassWeights").split())
    old="".join(s("TimeCarry").split())
    need("quadraticTapePrefix16quadraticW0R1SmallTape" in p
         and ".coeff13(quadraticTapeProductExprquadraticW0I3RightMassQ1TapeWtj)" in p
         and "(shift[1]16)" in p
         and "![([8],[3]),([-2],[-2]),([-4],[2])]" in w
         and "(quadraticC2Shifti)=quadraticI3RightMassWeightFullTapeclocki" in w
         and ".minus(c1)(c5)" in old, "live right mass, scale, weight or radical convention")
    return code


def guard_original_column(raw):
    def cs(name):
        return "".join(raw[PREFIX+name+".lean"].decode().split())
    need("funij=>balancedArchiveFlowguv(((archiveClockSlotj)++(w++archiveClockSloti)).mapaffine)" in
         cs("SDIRK8CleanOpeningArchiveCells")
         and "funij=>ifi=1thenm2j-m1jelsemij" in cs("SDIRK8RegularBilinearRows")
         and "|false,true=>p.z*M01-p.x*M02" in cs("SDIRK8CleanOpeningArchiveMiddle")
         and "colCross(ta:TwoK):=tfalsefalse*afalsetrue-tfalsetrue*afalsefalse" in cs("GradedTwoClockCofactors"),
         "literal original column orientation")


def projected_weights(m,h):
    mul,check=h["mul"],h["check"]
    def omprod(a,b):
        return (check(mul(a[0],b[0])+mul(8,mul(a[1],b[1]))),
                check(mul(a[0],b[1])+mul(a[1],b[0])))
    def sc(k,a):
        return tuple(mul(k,c) for c in a)
    def add(a,b):
        return tuple(check(x+y) for x,y in zip(a,b))
    def sub(a,b):
        return tuple(check(x-y) for x,y in zip(a,b))
    a=((8,3),(-2,-2),(-4,2))
    A,B,C,D,E,F=(omprod(a[i],a[j]) for i,j in FEATURES)
    rearN=[sc(-1,A),sc(-2,B),sc(-3,C),sub(add(B,C),sc(2,D)),sub(sc(2,C),sc(3,E)),sub(E,sc(3,F))]
    rearW=[sc(-1,A),sc(-1,B),sc(-1,C),sub(C,D),sc(-1,E),sc(-1,F)]
    banks=[[[[0,0] for _ in range(7)] for _ in FEATURES] for _ in (0,1)]

    def moment(s,i,j):
        # Fixed baseline exponents 2,1,0. Two entries after stripping.
        return (m[i+1+j+s],-m[i+j+s])

    for k,(i,j) in enumerate(COLUMNS):
        shift=SHIFTS[k]
        for f,(a,b) in enumerate(FEATURES):
            poly=[0,0,0]
            waves=((a,b),) if a==b else ((a,b),(b,a))
            for x,y in waves:
                A,B,C,D=(moment(2,x,i),moment(1,y,j),moment(2,x,j),moment(1,y,i))
                for r in range(2):
                    for q in range(2):
                        poly[r+q]=check(poly[r+q]+mul(A[r],B[q])-mul(C[r],D[q]))
            for bank,rear in zip(banks,(rearN,rearW)):
                for pos,v in enumerate(poly):
                    for limb in (0,1):
                        bank[f][shift+pos][limb]=check(bank[f][shift+pos][limb]+mul(rear[k][limb],v))
    need(all(abs(x).bit_length()<=52 for b in banks for p in b for q in p for x in q),
         "projected weight arithmetic cap")
    return banks


def primary_dots(h,code,paid,dp,weights):
    ps,lin,sh,wd=(h[k] for k in ("ps","lin","sh","weighted_dot"))
    grade=[[(dp[6],0,0,0)]+[Z0]*(N-1)]+[ps(dp[5-i],p[:N]) for i,p in enumerate(paid)]
    need(all(abs(x).bit_length()<=696 for p in grade for c in p for x in c),"homogeneous grade cap")
    six=[lin(tuple(i for i,_ in row),[grade[j] for _,j in row],N) for row in code]
    need(all(abs(x).bit_length()<=707 for p in six for c in p for x in c),"shared pair grade cap")
    shifted=[sh(p,s) for p,s in zip(six,SHIFTS)]
    arm=[wd(w,shifted) for w in weights]
    need(all(len(p)==16 and all(abs(x).bit_length()<=784 for v in p for x in v) for p in arm),
         "new mass operand window/cap")
    return arm


def independent_col_cross(h,paid,q0,q1,dp,m):
    check,mul,lin,ps,sh,sub,quad=(h[k] for k in ("check","mul","lin","ps","sh","pminus","quad"))
    P1,P2,P3=paid[:3]
    need(all(len(p)==17 for p in (P1,P2,P3,q0)) and len(q1)==16,"independent exact input slots")
    bank=[[(dp[3],0,0,0)]+[Z0]*(IND-1),ps(dp[2],P1),ps(dp[1],P2),P3]
    a=(sh(lin((0,0,-2,2),bank,IND),2),
       sh(lin((0,-4,10,-4),bank,IND),1),lin((-4,10,-8,2),bank,IND))
    f=[lin(m[j+1:j+4],a,IND) for j in range(6)]

    def om(c,k,p):
        return quad([tuple(check((c if i==0 else 0)+mul(k,x)) for i,x in enumerate(OMEGA))],p,IND)

    @lru_cache(maxsize=160)
    def flow(w,j):
        need(0<=j and j+len(w)<=5,"independent word bound")
        if not w:
            return f[j]
        p,q=flow(w[1:],j),flow(w[1:],j+1)
        if w[0]=="h":
            return sub(q,sh(p,1))
        if w[0]=="m":
            return ps(j+1,q)
        need(w[0]=="f","unexpected independent letter")
        return sub(ps(mul(2,j+1),q),sh(om(4,1,p),1))

    def cell(middle,j):
        # Rear index zero is a hop and is not reflected. The
        # marked FRONT slot is used verbatim in column 1.
        w=(("h",),("m",),())[j]+middle+("h",)
        # The only clean input here is the original fixed u.
        return sub(om(2,3,flow(("h","f")+w,0)),om(16,8,flow(("h","h")+w,0)))

    q1actual=[Z0]+ps(13,q1)
    def table(middle):
        a,b,c=[cell(middle,j) for j in range(3)]
        return a,sub(quad(q0,b,IND),quad(q1actual,c,IND))
    t00,t01=table(("h",))
    m00,m01=table(())
    a=quad(t00,m01,IND,only_one=True)
    b=quad(t01,m00,IND,only_one=True)
    return [check(x-y) for x,y in zip(a,b)]


def emit(h,weights,Ndot,Wdot,lo,hi):
    fmt,tape=h["fmt"],h["tape"]
    def wt(w):
        return "!["+",\n  ".join("!["+fmt([c[0] for c in p])+","+fmt([c[1] for c in p])+"]" for p in w)+"]"
    return f"""module

public import RKCert.ReviewedNative.{NS}W0I3RightMassWeights

@[expose] public section

/-! Data for the right mass pilot only; projected weights, two
dot operands, and one signed radical carry. No physical proof. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0I3RightMassNWeights : Fin 6→Fin 2→ZP :=
  {wt(weights[0])}

def quadraticW0I3RightMassWWeights : Fin 6→Fin 2→ZP :=
  {wt(weights[1])}

def quadraticW0I3RightMassN : QuadraticTimeTapes :=
  {tape(Ndot)}

def quadraticW0I3RightMassW : QuadraticTimeTapes :=
  {tape(Wdot)}

def quadraticW0I3RightMassOneBase : ℕ := {hex(BASE)}
def quadraticW0I3RightMassOneRemainder : ZP := {fmt(lo)}
def quadraticW0I3RightMassOneHigh : ZP := {fmt(hi)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
"""


def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    for flag in ("repo","out","selector"):
        ap.add_argument("--"+flag,action="append",required=True)
    a=ap.parse_args()
    need(len(a.repo)==len(a.out)==1 and a.selector==[SELECTOR],"exact single right mass selector")
    root,out=Path(a.repo[0]),Path(a.out[0])
    need(root.is_absolute() and root.is_dir() and root==root.resolve(),"canonical repo root")
    need(out.is_absolute() and out.parent.is_dir() and out.parent.resolve()==out.parent
         and not out.is_relative_to(root) and not os.path.lexists(out),"isolated absent output")
    need(len(PINS)==39,"fixed independent pin count")
    raw={k:pin(root,k,v) for k,v in PINS.items()}
    ibytes=sum(map(len,raw.values()))
    need(ibytes<=CAPS["input_bytes"],"aggregate input cap")
    xr,lr=json.loads(raw[OLD+"receipt.json"]),json.loads(raw[LEX+"receipt.json"])
    need(xr["generator_sha256"]==PINS[X] and lr["generator_sha256"]==PINS[PARSER],"lexical helper receipt drift")
    h,spec=helpers(raw)
    source=lambda name:raw[PREFIX+NS+name+".lean"].decode()
    mul,check,powers=(h[k] for k in ("mul","check","powers"))
    code=stock_codes(source,h)
    guard_original_column(raw)
    p13=powers(13,30)
    d=mul(4,p13[18])
    dp=powers(d,6)
    paid,q0,q1=input_tapes(source,h,spec,p13,d)
    m,mi=h["mass_routes"]()
    weights=projected_weights(m,h)
    Ndot,Wdot=primary_dots(h,code,paid,dp,weights)
    primary=h["primary_one"]
    exact=[check(x-mul(13,y)) for x,y in zip(primary(q0[:N],Ndot),primary(q1,Wdot))]
    need(len(exact)==31 and OBS["scalar_products"]==PRIMARY,"primary right mass ledger")
    lo,hi=exact[:N],exact[N:]
    ind=independent_col_cross(h,paid,q0,q1,dp,mi)
    need(len(ind)==17 and ind[0]==0 and ind[1:]==[mul(4,x) for x in lo],
         "original columnCross signed/shift mismatch")
    need(OBS["exact_divisions"]==72 and len(lo)==16 and len(hi)==15,"guarded width/division ledger")
    norm=h["pack_check"](q0[:N],q1,Ndot,Wdot,lo,hi)
    source_bytes=emit(h,weights,Ndot,Wdot,lo,hi).encode()
    order=(sha(source_bytes)+"  "+PREFIX+MODULE+".lean\n").encode()
    receipt={
        "status":"PASS","selector":SELECTOR,"generator_sha256":sha(Path(__file__).read_bytes()),
        "input_pins":PINS,"pinned_input_bytes":ibytes,"caps":CAPS,"observed":OBS,
        "retained":N,"high":len(hi),"radical_limb":1,"radix_bits":RADIX_BITS,"packed_norm_bits":norm,
        "primary_scalar_products":PRIMARY,"independent_actual_power_slots":[17,17,17],
        "independent_actual_q_slots":[17,16],"independent_raw_zero_slots":1,
        "independent_raw_scaled_head_matches":16,"scale":"13^30*D^6",
        "scope":"right mass data only; original colCross strict vs empty; no defect, other coordinate, or Lean",
    }
    rb=(json.dumps(receipt,sort_keys=True,indent=2)+"\n").encode()
    need(len(source_bytes)+len(order)+len(rb)<=CAPS["output_bytes"],"sealed output byte cap")
    out.mkdir()
    (out/(MODULE+".lean")).write_bytes(source_bytes)
    (out/"ORDER.sha256").write_bytes(order)
    (out/"receipt.json").write_bytes(rb)
    print(f"PASS {SELECTOR} {OBS['scalar_products']}/{OBS['packed_products']}/{OBS['exact_divisions']}"
          f" bits {OBS['scalar_bits']}/{OBS['packed_bits']} data {sha(source_bytes)} receipt {sha(rb)}")


if __name__=="__main__":
    main()
