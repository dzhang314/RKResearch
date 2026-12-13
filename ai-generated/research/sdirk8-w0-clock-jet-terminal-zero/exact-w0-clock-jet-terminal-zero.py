#!/usr/bin/env python3
"""One terminal comparison, only X*(G20*p_tail+c*q_tail) modulo X^21."""
import argparse
import hashlib
import json
import re
import resource
from pathlib import Path

SEL = "w0-clock-jet-terminal-zero"
COMMIT = "370f39ca371ebd184e1bac062f9823f4bf9057c1"
BASE = "ai-generated/lean/RKCert/ReviewedNative/"
STEM = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PRE = "ai-generated/research/sdirk8-w0-clock-jet-"
GUARD, ARMS, RIGHT_ONE, RIGHT_TAIL = (PRE+x+"/" for x in
                                      ("guard-product","two-arms","right-one","right-tail"))
SUPPORT = BASE+STEM+"W0ClockJetTerminalRead.lean"
SUPPORT_SHA = "c0d336dcdf79dbce7d3ded30794953dbf01ce4a126f774988116cbca622d6db2"
PINS = {
    BASE+"IntegerPolyRootReplay.lean": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    BASE+"IntegerPolyPacking.lean": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    BASE+"IntegerPackedExprEquality.lean": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    BASE+"IntegerPackedExprLowPrefix.lean": "ef2bac7337cbe7ca55a096aecf7eef633fda693180a4aaf15a2e39e48d143730",
    BASE+STEM+"TimeCarry.lean": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    BASE+STEM+"W0ClockJetArmsRead.lean": "d8d3d5c65706c53c383c126744510b3d86ff437f0aebdc6278febb857d3a3f08",
    BASE+STEM+"W0ClockJetArmsData.lean": "7a241e21659d2893668940646d21743711e0a9a9c3e3164b633e48e6a8bc1e06",
    BASE+STEM+"W0ClockJetArmsChecked.lean": "ceacbabe08930e7d5349882b7a031051a5d984b9a1c64228dd682999a0d1d799",
    BASE+STEM+"W0ClockJetGuardProductRead.lean": "509a3f192b9448dd765ebf73464831b51a01a1ee786250471e66360b29efdfd7",
    BASE+STEM+"W0ClockJetGuardProductData.lean": "89a779a2bb6a71392cfec2a31ba33acc706d4c64d2b5a3db91106130bac9aa11",
    BASE+STEM+"W0ClockJetGuardProductChecked.lean": "4220f7b8ab81d6015245fad42d3365a4b15cd2a78c22d5df6dd69d927923c792",
    BASE+STEM+"W0ClockJetRightRead.lean": "491e8aba88c93f0f28168d667367ea04b9f887d6e7af40469b2dd1d846cc4145",
    BASE+STEM+"W0ClockJetRightTailRead.lean": "b04f617db841d3e244072e6db72c284d1c77078084206cdb69696f451e48206b",
    BASE+STEM+"W0ClockJetRightOneData.lean": "5a3dce47a2a81265f712c3dac7ca5b8ff3fb5cf02191dead05dc4ce83d38bfa6",
    BASE+STEM+"W0ClockJetRightTailData.lean": "f7d1dcf25aadb91c0941dbd79fd16111a2e1ea6977456465996e0eca5999d9fc",
    BASE+STEM+"W0ClockJetRightChecked.lean": "1ae7a39ee45af34ab3cc682b84fc404bd37bd62e91731045ddc76a407dd6d097",
    BASE+STEM+"W0ClockJetSyzygy.lean": "7515f6397d8bb16f6f3fb98e6f9c0495d79e42a80cf1da24d25d39c36516d04d",
    BASE+STEM+"W0I3IncidenceFinalIntModel.lean": "97249dd62609fbaf4c9d3d263b26b4e1eaaaf67d5acd3a901a7abaa36902fea5",
    BASE+STEM+"ClockCrossedFace.lean": "d21e59afcfe61aa32fde261210dc318299575e297e8876dca6ae8da6dbf080ec",
    GUARD+"ORDER.sha256": "91472c95401f7c945cff1eb58061004b0439d68343928ea3e2be6ab6980cc257",
    GUARD+"receipt.json": "6f65d341ab894e04ac555e5522fced14c2b9f4bb1acb890356781e4df4dca500",
    ARMS+"ORDER.sha256": "88cc819c686a8c1dbc9a09e04e5ea36d37e101755948d616d930136057106508",
    ARMS+"receipt.json": "dd0039dac4f4db3fee7be8ef0416cb9241029bc91927fcd0dbdcb2a87142f4ee",
    RIGHT_ONE+"ORDER.sha256": "a8a499c1968226715df186fc9bbfdf60191b4e41f0ba586358f050d85c31472e",
    RIGHT_ONE+"receipt.json": "f3ac4d009579aa50289f28ea4c2caf1d1773ab016cf22e0d1a3b60f750fe7453",
    RIGHT_TAIL+"ORDER.sha256": "56e3acbb7af649b98a84466186bc43f86e86b8c7fdb1904bf4109135d1d254d8",
    RIGHT_TAIL+"receipt.json": "a7dfd046e6b354cd0ed34d6131a795a4ab0f5a6bdaf9c456105adf21daabdca1",
}
WIDTH, RADIX, SHIFTED = 20, 1136, 21
BIG, MASK = 1 << RADIX, (1 << 23856)-1
CAPS = dict(input_file_bytes=65536,total_input_bytes=262144,receipt_bytes=16384,
            scalar_products=6836,packed_products=370,exact_divisions=0,
            scalar_bits=1136,packed_bits=46576,wall_seconds=10,memory_mib=256)
MONOMIALS = (((0,1),),((1,1),),((2,1),),((3,1),),
             ((0,-1),(2,10)),((1,-1),(3,10)),((0,-10),(2,99)))


def need(ok,msg):
    if not ok:
        raise SystemExit(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def get(path,digest):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=CAPS["input_file_bytes"],
         f"input path/size {path}")
    data = path.read_bytes()
    need(len(data)<=CAPS["input_file_bytes"] and sha(data)==digest,f"input hash {path}")
    return data


def key(n):
    return BASE+STEM+n+".lean"


def unique(items):
    a = {}
    for k,v in items:
        need(k not in a,f"duplicate receipt key {k}")
        a[k] = v
    return a


def body(s,n,ty,first=False):
    anchor = f"def {n} : {ty} :="
    need(s.count(anchor)==1,f"definition anchor {n}")
    tail = s.split(anchor,1)[1].strip()
    return "".join(tail.split("\n" if first else "\n\n",1)[0].split())


def raw_row(s,n,where):
    need(s.startswith("[") and s.endswith("]"),f"{where}: list wrapper")
    r = s[1:-1].split(",")
    need(len(r)==n and all(re.fullmatch(r"-?0x[0-9a-f]+",x) for x in r),f"{where}: list grammar/length")
    return r


def vec4(s,n,where):
    need(s.startswith("![") and s.endswith("]"),f"{where}: vector wrapper")
    mid = s[2:-1].split("],[")
    need(len(mid)==4 and mid[0].startswith("[") and mid[-1].endswith("]"),f"{where}: vector shape")
    mid[0],mid[-1] = mid[0][1:],mid[-1][:-1]
    return [raw_row("["+x+"]",n,f"{where}/{k}") for k,x in enumerate(mid)]


def check_ingress(f,support):
    gd,ar = key("W0ClockJetGuardProductData"),key("W0ClockJetArmsData")
    c1,ct = key("W0ClockJetRightOneData"),key("W0ClockJetRightTailData")
    for bank,d,label in ((GUARD,gd,"guard-product"),(ARMS,ar,"two-arms"),
                         (RIGHT_ONE,c1,"right-one"),(RIGHT_TAIL,ct,"right-tail")):
        r = json.loads(f[bank+"receipt.json"],object_pairs_hook=unique)
        order = f[bank+"ORDER.sha256"].decode().splitlines()
        need(order.count(f"{PINS[d]}  {d}")==1 and r["order_sha256"]==PINS[bank+"ORDER.sha256"] and
             r["selector"]=="w0-clock-jet-"+label,f"paid {label} order/receipt")
        if bank in (RIGHT_ONE,RIGHT_TAIL):
            need(r["lean_sha256"][d.split("/")[-1]]==PINS[d] and r["width_split"]==[21,18],f"paid c {label}")
            need(r["radical_limb"]==1 if bank==RIGHT_ONE else r["limbs"]==[0,2,3],
                 f"paid c limb order {label}")
        else:
            need(r["data_sha256"]==PINS[d],f"paid {label} source")
            if bank==GUARD:
                need(r["retained_unshifted_width"]==20 and r["shifted_modulus_power"]==21,"paid shifted G20")
            else:
                need(r["remainder_width"]==21 and r["carry_width"]==0 and
                     r["structural_head_slots_checked"]==8 and r["arms"]==["p=sU+bP","q=sQ+bV"],
                     "paid arm scopes/zero heads")
    syz = f[key("W0ClockJetSyzygy")].decode()
    need(syz.count("  gammaV*(q₀*(s*U+b*P))+c*(s*Q+b*V)\n")==1,"stock signs and association")
    arm = f[key("W0ClockJetArmsRead")].decode()
    need(arm.count("  .plus (quadraticTapeProductExpr s u j) (quadraticTapeProductExpr b v j)\n")==1,
         "stock two-product signs")
    clock = f[key("TimeCarry")].decode()
    fold = "![.minus(.minus(c0)(c4))(.coeff10(c6)),.minus(c1)(c5)," \
        ".plus(.plus(c2)(.coeff10(c4)))(.coeff99(c6)),.plus(c3)(.coeff10(c5))]"
    need("".join(clock.split()).count(fold)==1,"stock quartic fold")
    terminal = support.decode()
    need(body(terminal,"quadraticW0ClockJetTerminalBase","ℕ") == hex(BIG) and
         terminal.count("  .times (.atom [0,1]) (quadraticW0ClockJetTerminalExpr j)\n")==1 and
         terminal.count("  lowEqualCheck quadraticW0ClockJetTerminalBase 21 (quadraticW0ClockJetTerminalShiftExpr j) []\n")==1,
         "sealed shifted empty check")


def replay(f):
    obs = dict(scalar_products=0,packed_products=0,exact_divisions=0,scalar_bits=0,packed_bits=0)

    def lim(x,kind):
        k = kind+"_bits"
        bits = abs(x).bit_length()
        need(bits<=CAPS[k],f"{kind} register cap")
        obs[k] = max(obs[k],bits)
        return x

    def mul(x,y,kind="scalar"):
        k = kind+"_products"
        obs[k] += 1
        need(obs[k]<=CAPS[k],f"{kind} product cap")
        return lim(lim(x,kind)*lim(y,kind),kind)

    def norm(row):
        return lim(sum(map(abs,row)),"scalar")

    def pack(row):
        a = 0
        for x in reversed(row):
            a = lim(mul(a,BIG,"packed")+x,"packed")
        return a

    def decode(matrix,bits,where):
        res = []
        for k,row in enumerate(matrix):
            v = []
            for j,h in enumerate(row):
                need(re.fullmatch(rf"-?0x[0-9a-f]{{1,{(bits+3)//4}}}",h),f"{where} input token {k},{j}")
                n = int(h,16)
                need(abs(n).bit_length()<=bits,f"{where} input bits {k},{j}")
                v.append(lim(n,"scalar"))
            res.append(v)
        return res

    a = f[key("W0ClockJetArmsData")].decode()
    head = body(a,"quadraticW0ClockJetArmRemainder","Bool→QuadraticTimeTapes")
    need(head.startswith("funrear=>ifrearthen"),"arm selector grammar")
    q_p = head.removeprefix("funrear=>ifrearthen").split("else")
    need(len(q_p)==2,"one true q arm and one false p arm")
    q,p = (vec4(q_p[0],21,"q (true)"),vec4(q_p[1],21,"p (false)"))
    need(all(r[0]=="0x0" for r in p+q),"all eight head slots before tailing")
    p = decode([r[1:] for r in p],384,"p tail")
    q = decode([r[1:] for r in q],728,"q tail")

    g = f[key("W0ClockJetGuardProductData")].decode()
    g = decode(vec4(body(g,"quadraticW0ClockJetGuardProductRemainder","QuadraticTimeTapes"),20,"G20"),720,"G20")
    c = []
    for j,name in enumerate(("Zero","One","Two","Three")):
        n = "W0ClockJetRight"+("One" if j==1 else "Tail")+"Data"
        tok = body(f[key(n)].decode(),"quadraticW0ClockJetRight"+name+"Remainder","ZP",first=True)
        c.append(raw_row(tok,21,f"c / limb {j}"))
    c = decode(c,384,"paid c remainder")

    raw = [[0]*WIDTH for _ in range(7)]
    raw_norm = [0]*7
    packed = [0]*4
    for left,right in ((g,p),(c,q)):
        ln,rn = [norm(v) for v in left],[norm(v) for v in right]
        lp,rp = [pack(v) for v in left],[pack(v) for v in right]
        for l in range(4):
            for r in range(4):
                d = l+r
                s = raw[d]
                for i in range(WIDTH):
                    for j in range(WIDTH-i):
                        s[i+j] = lim(s[i+j]+mul(left[l][i],right[r][j]),"scalar")
                raw_norm[d] = lim(raw_norm[d]+mul(ln[l],rn[r]),"scalar")
                pair = mul(lp[l],rp[r],"packed")
                for k,m in MONOMIALS[d]:
                    v = pair if m==1 else -pair if m==-1 else mul(m,pair,"packed")
                    packed[k] = lim(packed[k]+v,"packed")

    n0,n1,n2,n3,n4,n5,n6 = raw_norm
    norms = (n0+n4+mul(10,n6),n1+n5,n2+mul(10,n4)+mul(99,n6),n3+mul(10,n5))
    for i,(r0,r1,r2,r3,r4,r5,r6) in enumerate(zip(*raw)):
        slots = (r0-r4-mul(10,r6),r1-r5,r2+mul(10,r4)+mul(99,r6),r3+mul(10,r5))
        for j,x in enumerate(slots):
            need(lim(x,"scalar")==0,f"nonzero direct t^{i} z^{j}: sign {'+' if x>0 else '-'}, bits {abs(x).bit_length()}")
    for j in range(4):
        shifted = lim(packed[j] << RADIX,"packed")
        need((shifted & MASK)==0,f"nonzero independent shifted residue in z limb {j}")
        need(lim(norms[j],"scalar")<BIG,f"full stock bound in z limb {j}")
    need(obs["scalar_products"]==6836 and obs["packed_products"]==370,"exact operation ledger")
    return obs


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument("--selector",action="append",choices=[SEL],required=True)
    p.add_argument("--repo",type=Path,required=True)
    p.add_argument("--symbolic",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    a = p.parse_args()
    need(a.selector==[SEL],"one fixed terminal selector")
    out = a.out.absolute()
    need(out.parent.is_dir() and not out.exists() and not out.is_symlink(),"fresh output only")
    resource.setrlimit(resource.RLIMIT_AS,(256*1024*1024,256*1024*1024))
    f = {k:get(a.repo/k,v) for k,v in PINS.items()}
    support = get(a.symbolic,SUPPORT_SHA)
    need(len(f)==27 and sum(map(len,f.values()))+len(support)<=CAPS["total_input_bytes"],"total pinned input bytes")
    need(WIDTH+1==SHIFTED and RADIX*SHIFTED==23856,"shifted radix configuration")
    check_ingress(f,support)
    obs = replay(f)

    receipt = json.dumps({
        "selector":SEL,"issue_commit":COMMIT,"source_pins":{**PINS,SUPPORT:SUPPORT_SHA},
        "generator_sha256":sha(Path(__file__).read_bytes()),"radix_bits":RADIX,
        "direct_zero_slots":80,"independent_shifted_zero_residues":4,"stock_norm_guards":4,
        "width":WIDTH,"shifted_modulus_power":SHIFTED,"caps":CAPS,"observed":obs,
        "scope":"Pure exact zero for the shifted paid-input terminal. No fixtures, stock proof, or other scope.",
    },sort_keys=True,indent=2).encode()+b"\n"
    need(len(receipt)<=CAPS["receipt_bytes"],"receipt bytes")
    out.mkdir(exist_ok=False)
    (out/"receipt.json").write_bytes(receipt)


if __name__ == "__main__":
    main()
