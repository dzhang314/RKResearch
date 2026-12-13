#!/usr/bin/env python3
"""One exact r1 linear target audit on paid D29 and H29.

Two scalar forms, the literal original q1 branch, no other residual,
carry, determinant, packing, coefficient output, or Lean invocation.
"""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
SEL = "w0-r1-linear-fit"
METHOD = "ai-generated/research/sdirk8-w0-r0-linear-fit/exact-w0-r0-linear-fit.py"
OLD_RECEIPT = "ai-generated/research/sdirk8-w0-r0-linear-fit/receipt.json"
PINS = {
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1PhysicalScale.lean": "8842b61ae6d6974f632dd08b2a155e8bf0171dbef610ceb843d85fcf4e85ff28",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotZeroData.lean": "26a002b9ad62920a613f5dff7611e94eb454f5d9aa4e434b22c5f1ee8b801a9a",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotZeroChecked.lean": "46b38beee2f4a9fc49d9a7769a0a87b92d3174aa2fd9ad21e7ab06092f0faca5",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotOneData.lean": "3ff2a7d1b477ff9b0d54091d9bea7e87b95ef91b662cbadcea4feafd6047a32e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotOneChecked.lean": "be50ef7694753d4294e6eaf6434917fa4da30e13c062940f6614e168567f432d",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotTwoData.lean": "e12b0e19e94ca0a8b9b1f49b71993ee18a174aff9b6ae35a19ec02274cbd4978",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotTwoChecked.lean": "2104d15ef3b0e9d5e5f505e9282e7ee7f4ab74b648430c02a6400adb4dc1aee8",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotThreeData.lean": "a39f99c0f3858c8537fb5e14e443855bbf62c3ee4f5b2482510ec11a30913eb7",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotThreeChecked.lean": "955e06bd52a0eb3ed64f90fedb505b51f40008be7d67e3c7b3b16594c86ab6da",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotZeroData.lean": "aff3bc87a43894a0b4cc5c026ed12e8ab24fb3b368616ddcb2ad7239ff8f2e52",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotZeroChecked.lean": "eaf55cdac6f69fd2b8916eaf6e3d60546b0ea9824dd6eedbaaa1590d0e02f4af",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotOneData.lean": "9cc07d6d2846a75faf17317e67a2616c0cf44f1a2c4941c69ca51bfb50aa6083",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotOneChecked.lean": "ee093b535bb0f832fe16c280e1b4751ce8a2d29dc6ec51b7d6ea0f194e24ec45",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotTwoData.lean": "04e1341d48dcb0efa10c57c066e6faefa6d72dc4b7355b75a380215c88691ac2",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotTwoChecked.lean": "8f1ab728d89c9404107954ba86c3f9115d37b86e873043537f8fd8f1c6136889",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotThreeData.lean": "a605f02206f96d54630fd6e19fdcaed26b7a54fd37ac4477148d1f5419d6f05e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotThreeChecked.lean": "1d9191166b55ed9e1f759c79a6f337496740a2c6d64f5d196d9c4f47e256b7bd",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotChecked.lean": "cafdbdc82ef9d6d1243c8b051f59e150338b6ff47120f2567bb571078c6d4f33",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotTailAssembly.lean": "3a10a6d4010ec5ee44e21aa72c353df076c5a324b7603be53c5c69efc0428198",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearIngress.lean": "c02975fdc7c2fd6a0226dbf4367ad4442449b86aaefaac05b9fe5e22a5ff1e31",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotChecked.lean": "c0853e92723f902d6e74ef37aae07a98d4d8bf7281a92a2468bfbfee2f553995",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TapePrefix.lean": "b4a73c683290e593ccaf9dc872d6eddb4f7f09287b67f943d89f16bdcb9b7955",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TapePrefix.lean": "60cf8947cb2440e3c89f6aba02562c6304ed8264dbda3b11f59bfe072f8fe7e6",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TargetPalette.lean": "6cd6be32ff46be1d05b634ab1ee2cfb303b7ea21ee629a3c50f5d6cabf42dc17",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TargetRead.lean": "76ec1f73ba102c08d9b9cb1e188574387d3c3d1b8359732aa14c44e9d429d610",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1LinearSlots.lean": "a45330ea7d48f7bbbb1a8cbe12169b78c07f5310ca65c80e4a43d49b5a94b4da",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DenominatorPalette.lean": "0774dc0de1ae5e2ba33636d6b2437fc255c51ef51d605e0d0693c9902cb9e8ac",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TargetPalette.lean": "1a913d8358093718a44ded270fe4529e5d7b7619abf09c389b13e689a8895b97",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticStrippedCentreData.lean": "f592b96f574b2e158a346fdb78a76d256e2d8fd2e3db453761d3d901533c19c2",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticW0TapeInput.lean": "94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticR0StrictBank.lean": "bd21ac05f1914003cec83582e6ee7eb02481e38ab169aa109d676fe84547790e",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry.lean": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "ai-generated/research/sdirk8-w0-r0-linear-fit/exact-w0-r0-linear-fit.py": "d63a7946f26afb4c76504557e61805332b6f526cd5a193a4d9d73c5dae9ca40d",
    "ai-generated/research/sdirk8-w0-r0-linear-fit/receipt.json": "a6a075eeb4477e30c50607cd30d8acc3cb4e6ffdc6599c29fed2f3523114349c",
    "ai-generated/research/sdirk8-w0-hq-stripped-tail/zero/ORDER.sha256": "69517ad2398e1bd818b941ce24fd4aab525c2e61905d64b795a732a88576a456",
    "ai-generated/research/sdirk8-w0-hq-stripped-tail/zero/receipt.json": "34bc5de52bd3af4764526b954d1d85ae41577d3ce8b05c8d794d1bfbf8bf704f",
    "ai-generated/research/sdirk8-w0-hq-stripped-one/ORDER.sha256": "52edf1a4090fc2f5b58f767339fa31d2dbbec0eba004e77cbb523e6ce46c2c10",
    "ai-generated/research/sdirk8-w0-hq-stripped-one/receipt.json": "e16de1f646060c8db1b47d2b0d400d91cb2d0dedd7cfa7069cae1646f8b7a30c",
    "ai-generated/research/sdirk8-w0-hq-stripped-tail/two/ORDER.sha256": "517446adf4162e8f1cd4a13aea3e30241a0f03c142c2d3b2328d1222232dfd12",
    "ai-generated/research/sdirk8-w0-hq-stripped-tail/two/receipt.json": "b8945dc2d0ec0af078fd1e29fef9e3bd28c81a718666ea81a3d64cba4c133942",
    "ai-generated/research/sdirk8-w0-hq-stripped-tail/three/ORDER.sha256": "fd6570963ff805e2b53e332ea4e4b9e08bce882150c5be1158f3a4993fd265c3",
    "ai-generated/research/sdirk8-w0-hq-stripped-tail/three/receipt.json": "a0bbd0a6298fb4bf3f1cae6d30fff87c3a587873d1e80b0d5b278193c1d4ec2b",
}
LABELS = ("Zero","One","Two","Three")
DIGITS = (290,290,291,291)
CAPS = {"input_file_bytes":32768,"input_total_bytes":327680,"output_total_bytes":16384,
        "scalar_products":1773,"scalar_bits":1300,"packed_products":0,"exact_divisions":0}


def need(ok,msg):
    if not ok:
        raise SystemExit(msg)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def lean(name):
    return PREFIX+NS+name+".lean"


def archive(label):
    base = "ai-generated/research/sdirk8-w0-hq-stripped-"
    return base+"one/" if label=="One" else base+"tail/"+label.lower()+"/"


def pin(path,h):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=CAPS["input_file_bytes"],
         f"bad input file {path}")
    raw = path.read_bytes()
    need(len(raw)<=CAPS["input_file_bytes"] and sha(raw)==h,f"input mismatch {path}")
    return raw


def locked(repo):
    blobs = {name:pin(repo/name,digest) for name,digest in PINS.items()}
    size = sum(map(len,blobs.values()))
    need(len(blobs)==42 and sum(k.endswith(".lean") for k in blobs)==32 and
         size==305177 and size<=CAPS["input_total_bytes"],"fixed source count or size")
    rec = json.loads(blobs[OLD_RECEIPT])
    need(rec["selector"]=="w0-r0-linear-fit" and rec["generator_sha256"]==PINS[METHOD],
         "old method receipt mismatch")
    for j,label in enumerate(LABELS):
        d = lean("W0R0Dot"+label+"Data")
        need(rec["input_pins"][d]==PINS[d],"old checked determinant ancestry")
        arc = archive(label)
        expected = lean("W0R12HQDot"+label+"Data")
        order = f"{PINS[expected]}  {expected}\n".encode("ascii")
        hq = json.loads(blobs[arc+"receipt.json"])
        need(blobs[arc+"ORDER.sha256"]==order and hq["order_sha256"]==sha(order) and
             hq["selector"]=="h-dot-q-stripped-"+label.lower() and
             hq["lean_sha256"]==PINS[expected] and hq["radical_limb"]==j and hq["split"]==[31,30] and
             hq["external_scale_products"]==0,"wrong paid H dot Q receipt")
    B = {"__name__":"_rk_w0_r1_small_methods_only","__file__":str(repo/METHOD)}
    exec(compile(blobs[METHOD],str(repo/METHOD),"exec"),B)
    need(B["NS"]==NS and B["PREFIX"]==PREFIX and
         B["obs"]=={"scalar_products":0,"scalar_bits":0,"packed_products":0,"exact_divisions":0},
         "old scalar helper schema")
    B["CAPS"] = dict(CAPS)
    text = {k:v.decode("utf-8") for k,v in blobs.items() if k.endswith(".lean")}
    return B,text,size


def links(B,c):
    before = B["between"]

    def lhs(name,begin,end,want):
        need(before(c[lean(name)],begin,end)==want,f"source link mismatch: {name} / {begin}")

    lhs("W0R0DotChecked","def quadraticW0R0DotCheckedTape : QuadraticTimeTapes :=",
        "theorem quadratic_w0_r0_dot_det_read ",
        "quadraticW0R0DotTapequadraticW0R0DotZeroRemainderquadraticW0R0DotTwoRemainder"
        "quadraticW0R0DotThreeRemainder")
    lhs("W0R0DotTailAssembly","def quadraticW0R0DotTape (r0 r2 r3 : ZP) : QuadraticTimeTapes :=",
        "theorem quadratic_w0_r0_dot_det_read_of_rest ","![r0,quadraticW0R0DotOneRemainder,r2,r3]")
    lhs("W0R12HQDotChecked","def quadraticW0R12HQDotCheckedTape : QuadraticTimeTapes :=",
        "theorem quadratic_w0_r12_hq_dot_checked_length",
        "![quadraticW0R12HQDotZeroRemainder,quadraticW0R12HQDotOneRemainder,"
        "quadraticW0R12HQDotTwoRemainder,quadraticW0R12HQDotThreeRemainder]")
    lhs("W0R2TapePrefix","def quadraticR2DropThree (p : QuadraticTimeTapes) : QuadraticTimeTapes :=",
        "def quadraticW0R2BareD","funj=>(pj).drop3")
    lhs("W0R2TapePrefix","def quadraticW0R2BareD : QuadraticTimeTapes :=",
        "def quadraticW0R2BareHP","quadraticR2DropThree(quadraticTapePrefix32quadraticW0R0DotCheckedTape)")
    lhs("W0R1TapePrefix","def quadraticW0R1BareH : QuadraticTimeTapes :=",
        "theorem quadratic_w0_r1_bare_H_length","funk=>(quadraticW0R12HQDotCheckedTapek).drop2")
    lhs("W0R1LinearSlots","def quadraticW0R1Omega (q : Fin 4→ℤ) : Fin 4→ℤ :=",
        "def quadraticW0R1Mix","![-q1-q3,-9*q0-q2,q1+9*q3,q0+q2]")
    lhs("W0R1LinearSlots","def quadraticW0R1Mix (d h : Fin 4→ℤ) (k : Fin 4) : ℤ :=",
        "def QuadraticW0R1LinearSlotFit","4*dk-quadraticW0R1Omegadk+12*hk+4*quadraticW0R1Omegahk")
    lhs("W0R1LinearSlots","def QuadraticW0R1LinearSlotFit (k : Fin 4) (i : Fin 29) : Prop :=",
        "private def r1Radical",
        "quadraticW0R1Mix(funj=>(quadraticW0R2BareDj).getDi.val0)"
        "(funj=>(quadraticW0R1BareHj).getDi.val0)k=(quadraticW0R1OuterScale:ℤ)*quadraticW0R1SmallNumeratorik")
    lhs("W0R1TargetRead","def quadraticW0R1SmallNumerator (i : Fin 29) (k : Fin 4) : ℤ :=",
        "def quadraticW0R1SmallTape","(quadraticStrippedCentreQ1i.succk).1*(13:ℤ)^(29-quadraticW0R1DenExponentik)")
    lhs("W0R1TargetRead","def quadraticW0R1SmallTape : QuadraticTimeTapes :=",
        "theorem quadratic_w0_r1_small_tape_length","funk=>List.ofFn(funi=>quadraticW0R1SmallNumeratorik)")
    lhs("W0R1TargetPalette","def quadraticW0R1DenExponent (i : Fin 29) (k : Fin 4) : ℕ :=",
        "theorem quadratic_w0_r1_original_zero","(quadraticW0R1DenIndexik).val+1")
    need("t^3*((4-w)*quadraticTapeReadtzquadraticW0R2BareD+"
         "(12+4*w)*quadraticTapeReadtzquadraticW0R1BareH)=(16*d^13)*quadraticW0R12PeeledR1tuv:=by" in
         B["compact"](c[lean("W0R1PhysicalScale")]),"wrong actual signed linear endpoint")
    lhs("TimeCarry","def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
        "def quadraticTapeCarryCheck",
        "letc:=quadraticRawTapeProductpq![.minus(.minus(c0)(c4))(.coeff10(c6)),"
        ".minus(c1)(c5),.plus(.plus(c2)(.coeff10(c4)))(.coeff99(c6)),.plus(c3)(.coeff10(c5))]")
    need("(z^3-9*z)*(q₀+q₁*z+q₂*z^2+q₃*z^3)="
         "(-q₁-q₃)+(-9*q₀-q₂)*z+(q₁+9*q₃)*z^2+(q₀+q₂)*z^3" in
         B["compact"](c[lean("R0StrictBank")]),"stock omega stencil mismatch")
    for name,key,value in (("W0R0DenominatorPalette","W0R0OuterScale","8*4^13*13^204"),
                           ("W0R2TargetPalette","W0R2SmallDen","13^29"),
                           ("W0R1TargetPalette","W0R1SmallDen","quadraticW0R2SmallDen"),
                           ("W0R1TargetPalette","W0R1OuterScale","26*quadraticW0R0OuterScale"),
                           ("W0TapeInput","W0Den","4*13^18")):
        need(re.findall(rf"^def quadratic{key} : ℕ := (.+)$",c[lean(name)],re.M)==[value],
             "wrong outside scale, palette denominator, or live D")


def chosen_branch(B,text):
    mark = "def quadraticStrippedCentreQ : Fin 3 → Fin 30 → Fin 4 → ℤ × ℕ :="
    need(text.count(mark)==1,"wrong original fraction ingress")
    s = text.split(mark,1)[1].lstrip()
    need(s.startswith("![!["),"wrong original table delimiter")
    pos = 2
    for branch in (0,1):
        while pos<len(s) and s[pos].isspace():
            pos += 1
        need(s[pos:pos+2]=="![","wrong original branch opener")
        depth,end = 0,None
        for j in range(pos+1,len(s)):
            if s[j]=="[":
                depth += 1
            elif s[j]=="]":
                depth -= 1
                if depth==0:
                    end = j
                    break
        need(end is not None and s[end+1:].lstrip().startswith(","),"wrong original branch boundary")
        if branch==1:
            return B["compact"](s[pos:end+1])
        pos = end+1+(len(s[end+1:])-len(s[end+1:].lstrip()))+1
    raise SystemExit("missing r1 branch")


def selected_inputs(B,c):
    before,rows = B["between"],B["vect_rows"]
    q = chosen_branch(B,c[lean("StrippedCentreData")])
    raw = rows(q,30)
    need(raw[0]=="(0x0,0x1),(0x0,0x1),(0x0,0x1),(0x0,0x1)","wrong leading original q1 slot")
    table = before(c[lean("W0R0DenominatorPalette")],
                   "def quadraticW0R0DenPalette : Fin 30→ℕ :=","def quadraticW0R0DenIndex")
    need(table.startswith("![") and table.endswith("]"),"wrong source palette")
    den = table[2:-1].split(",")
    need(len(den)==len(set(den))==30 and all(re.fullmatch(r"0x[0-9a-f]{1,28}",h) for h in den),
         "wrong source denominator words")
    grid = before(c[lean("W0R1TargetPalette")],"def quadraticW0R1DenIndex : Fin 29→Fin 4→Fin 29 :=",
                  "def quadraticW0R1DenExponent")
    pairs = []
    for src,ix in zip(raw[1:],rows(grid,29)):
        words = re.findall(r"\((-?0x[0-9a-f]{1,95}),(0x[0-9a-f]{1,27})\)",src)
        js = ix.split(",")
        need(len(words)==len(js)==4 and src==",".join(f"({n},{h})" for n,h in words) and
             all(re.fullmatch(r"[0-9]{1,2}",j) for j in js),"wrong original or index row")
        ii = [int(j) for j in js]
        need(all(0<=j<29 and h==den[j] and n not in ("0x0","-0x0")
                 for (n,h),j in zip(words,ii)),"r1 denominator does not match paid palette")
        pairs.append([(n,h,j+1) for (n,h),j in zip(words,ii)])

    out = []
    for symbol,width,lo,hi in (("W0R0Dot",33,3,32),("W0R12HQDot",31,2,31)):
        bank = []
        for label,cap in zip(LABELS,DIGITS):
            name = symbol+label
            x = before(c[lean(name+"Data")],f"def quadratic{name}Remainder : ZP :=",
                       f"def quadratic{name}Carry : ZP :=")
            need(x.startswith("[") and x.endswith("]"),"wrong paid tape list")
            a = x[1:-1].split(",")
            need(len(a)==width and a[:lo]==["0x0"]*lo,"wrong paid width or low zeros")
            tail = a[lo:hi]
            need(len(tail)==29 and all(re.fullmatch(rf"-?0x[0-9a-f]{{1,{cap}}}",k) for k in tail),
                 "signed paid 29-slice literal cap")
            bank.append(tail)
        out.append(bank)
    need(len(pairs)==29 and all(len(row)==4 for row in pairs),"wrong finite target size")
    return out,pairs,den[:29],sha(q.encode("ascii"))


def omega(m,g,a):
    return (g(-a[1]-a[3]),g(m(-9,a[0])-a[2]),g(a[1]+m(9,a[3])),g(a[0]+a[2]))


def folded(m,g,d,h):
    # A different grouping from the direct omega read: build 7 raw
    # radical coefficients for this single time index, not a time product.
    raw = [0]*7
    for k in range(4):
        raw[k] = g(m(4,d[k])+m(12,h[k]))
    for k in range(4):
        arm = g(m(4,h[k])-d[k])
        raw[k+3] = g(raw[k+3]+arm)
        raw[k+1] = g(raw[k+1]+m(-9,arm))
    return (g(g(raw[0]-raw[4])-m(10,raw[6])),g(raw[1]-raw[5]),
            g(g(raw[2]+m(10,raw[4]))+m(99,raw[6])),g(raw[3]+m(10,raw[5])))


def compare(B,words,targets,den):
    g,m,rep = (B[k] for k in ("guard","mul","repeat"))
    d,h = [[[g(int(s,16)) for s in row] for row in bank] for bank in words]
    powers = [1]
    for _ in range(29):
        powers.append(m(powers[-1],13))
    need([g(int(s,16)) for s in den]==powers[1:],"paid denominator power ladder mismatch")
    S0 = m(m(8,rep(4,13)),rep(13,204))
    S1 = m(26,S0)
    D = m(4,powers[18])
    gross = m(16,rep(D,13))
    need(m(S1,powers[29])==gross,"outside scale factor does not restore the exact common multiplier")
    main_slots,raw_slots = 0,0
    for i,row in enumerate(targets):
        di,hi = tuple(bank[i] for bank in d),tuple(bank[i] for bank in h)
        dw,hw = omega(m,g,di),omega(m,g,hi)
        direct = tuple(g(g(m(4,di[k])-dw[k])+g(m(12,hi[k])+m(4,hw[k]))) for k in range(4))
        independent = folded(m,g,di,hi)
        for k,(ns,ds,e) in enumerate(row):
            num,denom = g(int(ns,16)),g(int(ds,16))
            need(denom==powers[e] and denom>0 and num!=0,"guarded original signed fraction")
            slot = m(S1,m(num,powers[29-e]))
            need(direct[k]==slot,f"outside-scale mismatch at {(i,k)}")
            main_slots += 1
            need(m(denom,independent[k])==m(gross,num) and independent[k]==direct[k],
                 f"independent raw quartic/original fraction mismatch at {(i,k)}")
            raw_slots += 1
    need((main_slots,raw_slots)==(116,116) and tuple(B["obs"][k] for k in
         ("scalar_products","packed_products","exact_divisions"))==(1773,0,0),
         "fixed comparison size or multiplication ledger")
    return main_slots,raw_slots


def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument("--selector",required=True,action="append",choices=(SEL,))
    ap.add_argument("--repo",required=True,type=Path)
    ap.add_argument("--out",required=True,type=Path)
    args = ap.parse_args()
    need(args.selector==[SEL],"one fixed residual-one comparison")
    repo,out = args.repo,args.out
    need(repo.is_absolute() and repo.is_dir() and not repo.is_symlink(),"absolute canonical repo required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and
         not os.path.lexists(out) and repo.resolve() not in out.resolve().parents,
         "isolated absent output required")
    B,files,nbytes = locked(repo)
    links(B,files)
    words,target,den,branch = selected_inputs(B,files)
    a,b = compare(B,words,target,den)
    record = {"scope":"original W0 r1 linear comparison only, no Lean or tape output",
              "selector":SEL,"generator_sha256":sha(Path(__file__).read_bytes()),
              "input_pins":PINS,"input_total_bytes":nbytes,"branch_one_compact_sha256":branch,
              "input_time_layout":{"D":[33,3,32,29],"H":[31,2,31,29]},
              "discarded_structural_low_slots":[12,8],"literal_pre_scale_digits":DIGITS,
              "target_time_degrees":[1,29],"radical_limbs":[0,1,2,3],
              "denominator_exponents":[1,29],"L":"13^29","S1":"26*(8*4^13*13^204)",
              "gross_scale":"16*(4*13^18)^13","outside_scale_checks":a,"direct_original_fraction_checks":b,
              "caps":CAPS,"observed":B["obs"]}
    receipt = (json.dumps(record,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(receipt)<=CAPS["output_total_bytes"],"receipt byte cap")
    out.mkdir(exist_ok=False)
    with (out/"receipt.json").open("xb") as f:
        f.write(receipt)
    print(json.dumps({"selector":SEL,"observed":B["obs"],"receipt_sha256":sha(receipt),
                      "outside_scale_checks":a,"direct_original_fraction_checks":b},sort_keys=True))


if __name__=="__main__":
    main()
