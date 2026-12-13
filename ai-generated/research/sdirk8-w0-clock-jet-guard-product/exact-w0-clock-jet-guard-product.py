#!/usr/bin/env python3
"""One exact low width-20 packet for Gamma*Q0, asserted only after X."""
import argparse
import hashlib
import json
import re
import resource
from pathlib import Path

SEL = "w0-clock-jet-guard-product"
COMMIT = "c66decdb68a5c5e6ef3d935e1d075b04bd4c045d"
BASE = "ai-generated/lean/RKCert/ReviewedNative/"
STEM = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
NS = "RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace"
BANK = "ai-generated/research/sdirk8-w0-r2-factor-bank/"
SUPPORT = BASE+STEM+"W0ClockJetGuardProductRead.lean"
SUPPORT_SHA = "509a3f192b9448dd765ebf73464831b51a01a1ee786250471e66360b29efdfd7"
OUT_LEAN = STEM+"W0ClockJetGuardProductData.lean"
PINS = {
    BASE+"IntegerPolyRootReplay.lean": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    BASE+"IntegerPolyPacking.lean": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    BASE+"IntegerPackedExprEquality.lean": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    BASE+"IntegerPackedExprLowPrefix.lean": "ef2bac7337cbe7ca55a096aecf7eef633fda693180a4aaf15a2e39e48d143730",
    BASE+STEM+"TimeCarry.lean": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    BASE+STEM+"W0R12HCrossOne.lean": "dc43fb2222ea8d476545eab6d012089a078f4a4864e67b4b7028a015ad72bb63",
    BASE+STEM+"W0R2FactorTapes.lean": "41a3c9895ed627aa8dad7125260a3c3188a528f93812467708a80ab34d63415c",
    BASE+STEM+"W0R2FactorBankData.lean": "d615c91ff740a699976b5a3d683df01ae07995effc61aa0b62981a05d0c1d662",
    BASE+STEM+"W0R2FactorBankChecked.lean": "40f7f0fa47adb3bbd0da3212599294fd28efe19f57590fc12a56693311725ec3",
    BASE+STEM+"W0I3IncidenceOpeningQuotient.lean": "a2e0c5fe3bfdf4b04a0f78be10d624575cf95bd039fe021766a6090dcf6280aa",
    BASE+STEM+"W0ClockJetSyzygy.lean": "7515f6397d8bb16f6f3fb98e6f9c0495d79e42a80cf1da24d25d39c36516d04d",
    BASE+STEM+"StrippedCentreData.lean": "f592b96f574b2e158a346fdb78a76d256e2d8fd2e3db453761d3d901533c19c2",
    BASE+STEM+"W0R0DenominatorPalette.lean": "0774dc0de1ae5e2ba33636d6b2437fc255c51ef51d605e0d0693c9902cb9e8ac",
    BASE+STEM+"W0R0CommonTargetRead.lean": "74e4d3b5f78a2947f76d6a78d1cbb4a4b1a80ad5beab955c0205514270c74143",
    BANK+"ORDER.sha256": "77c290569fcb78feadfb8790288380bf8442b8d7a5f2c9c8f7b3466f4f67ddcf",
    BANK+"receipt.json": "a1e7fce610a92f8b5fa3742c7a08192f4e6ebbeb7c616ff6cf7e78db125afb7c",
}
WIDTH, INPUT, RADIX = 20, 21, 920
BIG, MASK21 = 1 << RADIX, (1 << 19320)-1
CAPS = dict(input_file_bytes=65536,total_input_bytes=196608,data_bytes=24576,
            total_output_bytes=32768,scalar_products=3742,packed_products=271,
            exact_divisions=0,scalar_bits=920,packed_bits=38640,wall_seconds=10,memory_mib=256)
MONOMIALS = (((0,1),),((1,1),),((2,1),),((3,1),),
             ((0,-1),(2,10)),((1,-1),(3,10)),((0,-10),(2,99)))


def need(ok,msg):
    if not ok:
        raise SystemExit(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def get(path,digest):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=CAPS["input_file_bytes"],
         f"source path/size: {path}")
    data = path.read_bytes()
    need(len(data)<=CAPS["input_file_bytes"] and sha(data)==digest,f"source hash: {path}")
    return data


def key(name):
    return BASE+STEM+name+".lean"


def unique(items):
    d = {}
    for k,v in items:
        need(k not in d,f"duplicate receipt key {k}")
        d[k] = v
    return d


def body(text,start,end=None):
    need(text.count(start)==1,f"start anchor: {start}")
    tail = text.split(start,1)[1]
    if end is None:
        return "".join(tail.strip().split("\n\n",1)[0].split())
    need(tail.count(end)==1,f"end anchor: {end}")
    return "".join(tail.split(end,1)[0].split())


def vec(s,n):
    need(s.startswith("![") and s.endswith("]"),"vector wrapper")
    a, stack, start = [], [], 2
    end = {"]":"[",")":"("}
    for i in range(2,len(s)-1):
        x = s[i]
        if x in "[(":
            stack.append(x)
        elif x in "])":
            need(stack and stack.pop()==end[x],"vector delimiter")
        elif x=="," and not stack:
            need(i>start,"empty vector field")
            a.append(s[start:i])
            start=i+1
    need(not stack and start<len(s)-1,"vector closure")
    a.append(s[start:-1])
    need(len(a)==n,"vector length")
    return a


def check_ingress(f):
    source = key("W0R2FactorBankData")
    r = json.loads(f[BANK+"receipt.json"],object_pairs_hook=unique)
    need(f[BANK+"ORDER.sha256"]==f"{PINS[source]}  {source}\n".encode() and
         r["lean_sha256"]==PINS[source] and r["order_sha256"]==PINS[BANK+"ORDER.sha256"] and
         r["selector"]=="w0-r2-linear-factor-bank" and r["literal_dimensions"]["Gamma"]==[4,29] and
         r["output_coefficient_bits"][1]==698 and r["guard"]=="P6-4D*P5+5D^2*P4-2D^3*P3" and
         b"theorem quadratic_w0_r2_guard29_literal_eq :" in f[key("W0R2FactorBankChecked")],
         "paid Gamma provenance; no formula replay")
    a = f[key("W0ClockJetSyzygy")].decode()
    need(a.count("(quadraticTapeRead t z (quadraticW0R2GuardTape 21))\n    (q 0) (q 1)") == 1,
         "original clock Gamma and Q0")
    s = f[key("W0I3IncidenceOpeningQuotient")].decode()
    need(s.count("![quadraticTapeRead t z (quadraticTapePrefix width quadraticW0R0SmallTape),")==1,"live Q0 ingress")
    a = f[key("W0R0CommonTargetRead")].decode()
    need(body(a,"def quadraticW0R0SmallNumerator (i : Fin 30) (k : Fin 4) : ℤ :=",
              "def quadraticW0R0SmallTape") ==
         "(quadraticStrippedCentreQ0ik).1*(13:ℤ)^(30-quadraticW0R0DenExponentik)" and
         body(a,"def quadraticW0R0SmallTape : QuadraticTimeTapes :=",
              "def quadraticW0R0ShiftedSmallTape") ==
         "funk=>List.ofFn(funi=>quadraticW0R0SmallNumeratorik)","original normalized Q0")
    a = f[key("W0R0DenominatorPalette")].decode()
    need(body(a,"def quadraticW0R0DenExponent (j : Fin 30) (k : Fin 4) : ℕ :=",
              "theorem quadratic_w0_r0_den_palette_read")=="(quadraticW0R0DenIndexjk).val+1",
         "original Q0 rank")
    a = f[key("W0R12HCrossOne")].decode()
    need(body(a,"def quadraticTapePrefix (width : ℕ) (p : QuadraticTimeTapes) : QuadraticTimeTapes :=",
              "def quadraticCrossWidthLimbCheck")=="funi=>(pi).takewidth","live tape prefix")
    a = f[key("TimeCarry")].decode()
    fold = "![.minus(.minus(c0)(c4))(.coeff10(c6)),.minus(c1)(c5)," \
        ".plus(.plus(c2)(.coeff10(c4)))(.coeff99(c6)),.plus(c3)(.coeff10(c5))]"
    need("".join(a.split()).count(fold)==1,"stock signed radical fold")


def replay(f):
    obs = dict(scalar_products=0,packed_products=0,exact_divisions=0,scalar_bits=0,packed_bits=0)

    def lim(x,kind):
        key = kind+"_bits"
        bits = abs(x).bit_length()
        need(bits<=CAPS[key],f"{kind} register cap")
        obs[key] = max(obs[key],bits)
        return x

    def mul(x,y,kind="scalar"):
        key = kind+"_products"
        obs[key] += 1
        need(obs[key]<=CAPS[key],f"{kind} product cap")
        return lim(lim(x,kind)*lim(y,kind),kind)

    def norm(row):
        return lim(sum(map(abs,row)),"scalar")

    def pack(row):
        a = 0
        for x in reversed(row):
            a = lim(mul(a,BIG,"packed")+x,"packed")
        return a

    def word(s,bits,signed=True):
        need(re.fullmatch(("-?" if signed else "")+rf"0x[0-9a-f]{{1,{(bits+3)//4}}}",s),"literal token grammar")
        n = int(s,16)
        need(abs(n).bit_length()<=bits,"literal token bits")
        return lim(n,"scalar")

    gamma = []
    gd = f[key("W0R2FactorBankData")].decode()
    for row in vec(body(gd,"def quadraticW0R2Guard29Literal : QuadraticTimeTapes :=",f"end {NS}"),4):
        need(row.startswith("[") and row.endswith("]"),"Gamma literal row")
        ls = row[1:-1].split(",")
        need(len(ls)==29 and all(ls),"Gamma original width")
        gamma.append([word(x,584) for x in ls[:INPUT]])

    pa = f[key("W0R0DenominatorPalette")].decode()
    palette = vec(body(pa,"def quadraticW0R0DenPalette : Fin 30→ℕ :=","def quadraticW0R0DenIndex"),30)
    ranks = vec(body(pa,"def quadraticW0R0DenIndex : Fin 30→Fin 4→Fin 30 :=","def quadraticW0R0DenExponent"),30)
    src = f[key("StrippedCentreData")].decode()
    refs = vec(body(src,"def quadraticStrippedCentreQ : Fin 3 → Fin 30 → Fin 4 → ℤ × ℕ :=",f"end {NS}"),3)
    q0 = vec(refs[0],30)
    p13 = [1]
    for a in palette:
        p13.append(mul(13,p13[-1]))
        need(p13[-1]==word(a,116,False),"existing 13-power palette")
    q = [[] for _ in range(4)]
    for t in range(INPUT):
        for j,(x,i) in enumerate(zip(vec(q0[t],4),vec(ranks[t],4))):
            frac = re.fullmatch(r"\((-?0x[0-9a-f]+),(0x[0-9a-f]+)\)",x)
            need(frac and re.fullmatch(r"[0-9]{1,2}",i),f"Q0 grammar {t},{j}")
            e = int(i,10)+1
            need(1<=e<=30,f"Q0 rank {t},{j}")
            n,d = word(frac[1],276),word(frac[2],116,False)
            need(d==p13[e],f"Q0 exact positive denominator {t},{j}")
            v = mul(n,p13[30-e])
            need(abs(v).bit_length()<=312 and mul(v,d)==mul(n,p13[30]),f"Q0 canonical scaled limb {t},{j}")
            q[j].append(v)

    gn,qn = [norm(r) for r in gamma],[norm(r) for r in q]
    gp,qp = [pack(r) for r in gamma],[pack(r) for r in q]
    raw = [[0]*WIDTH for _ in range(7)]
    nr = [0]*7
    packed = [0]*4
    for l in range(4):
        for r in range(4):
            d = l+r
            c = raw[d]
            for i in range(WIDTH):
                for j in range(WIDTH-i):
                    c[i+j] = lim(c[i+j]+mul(gamma[l][i],q[r][j]),"scalar")
            nr[d] = lim(nr[d]+mul(gn[l],qn[r]),"scalar")
            v = mul(gp[l],qp[r],"packed")
            for k,m in MONOMIALS[d]:
                term = v if m==1 else -v if m==-1 else mul(m,v,"packed")
                packed[k] = lim(packed[k]+term,"packed")

    out = [[] for _ in range(4)]
    for c0,c1,c2,c3,c4,c5,c6 in zip(*raw):
        result = (c0-c4-mul(10,c6),c1-c5,c2+mul(10,c4)+mul(99,c6),c3+mul(10,c5))
        for k,v in enumerate(result):
            out[k].append(lim(v,"scalar"))
    n0,n1,n2,n3,n4,n5,n6 = nr
    bounds = (n0+n4+mul(10,n6),n1+n5,n2+mul(10,n4)+mul(99,n6),n3+mul(10,n5))
    for k,lo in enumerate(out):
        need(len(lo)==WIDTH,f"guard product output width {k}")
        delta = lim(packed[k]-pack(lo),"packed")
        shifted = lim(delta << RADIX,"packed")
        need((shifted & MASK21)==0,f"shifted signed residue working limb {k}")
        need(lim(bounds[k]+norm(lo),"scalar")<BIG,f"shifted full norm limb {k}")
    need(obs["scalar_products"]==3742 and obs["packed_products"]==271,"exact operation ledger")
    return out,obs


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument("--selector",action="append",choices=[SEL],required=True)
    p.add_argument("--repo",type=Path,required=True)
    p.add_argument("--symbolic",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    a = p.parse_args()
    need(a.selector==[SEL],"one fixed guard-product selector")
    out = a.out.absolute()
    need(out.parent.is_dir() and not out.exists() and not out.is_symlink(),"fresh output only")
    resource.setrlimit(resource.RLIMIT_AS,(256*1024*1024,256*1024*1024))
    f = {name:get(a.repo/name,d) for name,d in PINS.items()}
    support = get(a.symbolic,SUPPORT_SHA)
    need(len(f)==16 and sum(map(len,f.values()))+len(support)<=CAPS["total_input_bytes"],"input set/total bytes")
    check_ingress(f)
    need(INPUT==WIDTH+1 and RADIX*INPUT==19320,"time and signed residue width")
    rows,obs = replay(f)

    literal = "!["+",\n    ".join("["+(",".join(hex(x) for x in row))+"]" for row in rows)+"]"
    data = (f"module\n\npublic import RKCert.ReviewedNative.{STEM}W0ClockJetGuardProductRead\n\n"
            f"@[expose] public section\n\nnamespace {NS}\n\n"
            f"def quadraticW0ClockJetGuardProductBase : ℕ := {hex(BIG)}\n\n"
            f"def quadraticW0ClockJetGuardProductRemainder : QuadraticTimeTapes :=\n  {literal}\n\n"
            f"end {NS}\n").encode()
    order = f"{sha(data)}  {BASE+OUT_LEAN}\n".encode()
    receipt = json.dumps({
        "selector":SEL,"issue_commit":COMMIT,"source_pins":{**PINS,SUPPORT:SUPPORT_SHA},
        "generator_sha256":sha(Path(__file__).read_bytes()),"data_sha256":sha(data),"order_sha256":sha(order),
        "radix_bits":RADIX,"input_width":INPUT,"retained_unshifted_width":WIDTH,"shifted_modulus_power":INPUT,
        "q0_rational_lift_checks":84,"guarded_shifted_residue_checks":4,"caps":CAPS,"observed":obs,
        "scope":"Pure literal G20, certifiable only after X. No unshifted degree 20, new Gamma or terminal value.",
    },sort_keys=True,indent=2).encode()+b"\n"
    need(len(data)<=CAPS["data_bytes"] and len(data)+len(order)+len(receipt)<=CAPS["total_output_bytes"],
         "output bytes cap")
    out.mkdir(exist_ok=False)
    for path,raw in ((OUT_LEAN,data),("ORDER.sha256",order),("receipt.json",receipt)):
        (out/path).write_bytes(raw)


if __name__ == "__main__":
    main()
