#!/usr/bin/env python3
"""One exact width-21 checkpoint for p=sU+bP and q=sQ+bV only."""
import argparse
import hashlib
import json
import re
import resource
from pathlib import Path

SEL = "w0-clock-jet-two-arms"
COMMIT = "0ae27e7441bedc1a26b5f401cba033bff67c948e"
BASE = "ai-generated/lean/RKCert/ReviewedNative/"
STEM = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
NS = "RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace"
SUPPORT = BASE+STEM+"W0ClockJetArmsRead.lean"
SUPPORT_SHA = "d8d3d5c65706c53c383c126744510b3d86ff437f0aebdc6278febb857d3a3f08"
OUT_LEAN = STEM+"W0ClockJetArmsData.lean"
RAW_LINEAR = "ai-generated/research/sdirk8-w0-clock-jet-linear/"
PINS = {
    BASE+"IntegerPolyRootReplay.lean": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    BASE+"IntegerPolyPacking.lean": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    BASE+"IntegerPackedExprEquality.lean": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    BASE+"IntegerPackedExprLowPrefix.lean": "ef2bac7337cbe7ca55a096aecf7eef633fda693180a4aaf15a2e39e48d143730",
    BASE+STEM+"TimeCarry.lean": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    BASE+STEM+"W0R12HCrossOne.lean": "dc43fb2222ea8d476545eab6d012089a078f4a4864e67b4b7028a015ad72bb63",
    BASE+STEM+"W0ClockJetSyzygy.lean": "7515f6397d8bb16f6f3fb98e6f9c0495d79e42a80cf1da24d25d39c36516d04d",
    BASE+STEM+"W0ClockJetLinearRead.lean": "21b37de043c0d3f8ebe896feb38e455e95d7007e8b5294be1096b971ee175b49",
    BASE+STEM+"W0ClockJetLinearData.lean": "e604af6b2c808754728f9480cdd210d3ea733745941e9fe3b04b006093e13e5f",
    BASE+STEM+"W0ClockJetLinearChecked.lean": "5449f15357ab52a84df52591a609ec7f3876f1f00525a0750ec99e326f9a8e72",
    BASE+STEM+"W0C0StrictData.lean": "1d762c2c30a95617de2441a6ee67b29d144f8b18bd50ead3a68f0dbf1e215cd9",
    BASE+STEM+"W0C1StrictData.lean": "71226f6ed99ca9e44fcfedfdec23026efa4ec14b1071f7d0d120ba0daaae4ef0",
    BASE+STEM+"W0C2StrictData.lean": "317038d682889560221a603745e08372e4bae348fc01376f66af4d8d60b7e19d",
    BASE+STEM+"W0C3StrictData.lean": "45858a108c53bba9cd0b6e2e7718cdd5b201477c499df6493372dfdd921f6621",
    BASE+STEM+"W0C0StrictChecked.lean": "fbd190cd977bf05e556d040189ffd64df55d3dfe52c8debd52eee0a281a43e73",
    BASE+STEM+"W0C1StrictChecked.lean": "2c3f845568fd54e1ccd7143ab6b84dd8bee262047f08e5537b0a4f98ca8c14d0",
    BASE+STEM+"W0C2StrictChecked.lean": "6cc1b096960d60b0cea864cc6929d6d5715d9ce801e0f5b939a3016b77bc7a5e",
    BASE+STEM+"W0C3StrictChecked.lean": "2bd4219c7c3f756aa7bdfc25d88d25d7e1eb23895a067901eb7b5d8da6a79f9c",
    RAW_LINEAR+"ORDER.sha256": "cca959527f1967e0bf3a1979a8b21ae5cb13e5fd154915c7b10cb41b73e9be45",
    RAW_LINEAR+"receipt.json": "45d94fc9487296206c49e0f982bed1437ed4bf7ecbac09de32ab5d899b392320",
    RAW_LINEAR+"CHECKED.sha256": "ee407a4a429fd693b3b82c4974a1915098b4641d89aed90c9621c36d5da1c640",
}
WIDTH, RADIX = 21, 928
BIG, SHIFT = 1 << RADIX, 1 << 19488
CAPS = dict(input_file_bytes=65536, total_input_bytes=262144, data_bytes=36864,
            total_output_bytes=49152, scalar_products=15024, packed_products=764,
            exact_divisions=0, scalar_bits=928, packed_bits=38048, wall_seconds=10, memory_mib=256)
# For the independent packed path only: contributions of z^d, d=0..6.
MONOMIALS = (((0,1),),((1,1),),((2,1),),((3,1),),
             ((0,-1),(2,10)),((1,-1),(3,10)),((0,-10),(2,99)))
TAPES = (
    ("W0ClockJetLinearData", "quadraticW0ClockJetSLiteral", 21, 314),
    ("W0ClockJetLinearData", "quadraticW0ClockJetBLiteral", 21, 313),
    ("W0C0StrictData", "quadraticW0C0StrictTape", 29, 244),
    ("W0C1StrictData", "quadraticW0C1StrictTape", 29, 244),
    ("W0C2StrictData", "quadraticW0C2StrictRemainder", 33, 588),
    ("W0C3StrictData", "quadraticW0C3StrictRemainder", 33, 588),
)
ARMS = (((0,2),(1,3)),((0,4),(1,5)))


def need(ok,msg):
    if not ok:
        raise SystemExit(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def get(path,digest):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= CAPS["input_file_bytes"],
         f"input source path/size: {path}")
    data = path.read_bytes()
    need(len(data)<=CAPS["input_file_bytes"] and sha(data)==digest,f"input SHA: {path}")
    return data


def key(name):
    return BASE+STEM+name+".lean"


def unique(items):
    out = {}
    for k,v in items:
        need(k not in out,f"duplicate receipt key {k}")
        out[k] = v
    return out


def read_tape(s, symbol, length, bits):
    a = "def "+symbol+" : QuadraticTimeTapes :="
    need(s.count(a)==1,f"{symbol}: exact single definition")
    b = "".join(s.split(a,1)[1].strip().split("\n\n",1)[0].split())
    need(b.startswith("![") and b.endswith("]"),f"{symbol}: vector notation")
    ls = b[2:-1].split("],[")
    need(len(ls)==4 and ls[0].startswith("[") and ls[-1].endswith("]"),f"{symbol}: limb groups")
    ls[0],ls[-1] = ls[0][1:],ls[-1][:-1]
    out = []
    for k,row in enumerate(ls):
        slots = row.split(",")
        need(len(slots)==length and all(x and "[" not in x and "]" not in x for x in slots),
             f"{symbol}: original length limb {k}")
        values = []
        for j,c in enumerate(slots[:WIDTH]):
            need(re.fullmatch(rf"-?0x[0-9a-f]{{1,{(bits+3)//4}}}",c),f"{symbol}: input token {k},{j}")
            x = int(c,16)
            need(abs(x).bit_length()<=bits,f"{symbol}: input width {k},{j}")
            values.append(x)
        out.append(values)
    return out


def check_ingress(f):
    d = key("W0ClockJetLinearData")
    previous = json.loads(f[RAW_LINEAR+"receipt.json"],object_pairs_hook=unique)
    need(f[RAW_LINEAR+"ORDER.sha256"] == f"{PINS[d]}  {d}\n".encode() and
         previous["data_sha256"]==PINS[d] and previous["order_sha256"]==PINS[RAW_LINEAR+"ORDER.sha256"] and
         previous["selector"]=="w0-clock-jet-linear" and
         previous["dimensions"]=={"s":[4,21],"b":[4,21]} and
         previous["max_output_coefficient_bits"]==[314,313] and
         "theorem quadratic_w0_clock_jet_linear_literal_read" in f[key("W0ClockJetLinearChecked")].decode(),
         "checked literal ingress")
    syz = f[key("W0ClockJetSyzygy")].decode()
    need(syz.count("  let s:=(12+4*o)*q₀\n  let b:=2*q₁-(4-o)*q₀\n")==1 and
         syz.count("(q 0) (q 1) (q 2) (read quadraticW0C0StrictTape) (read quadraticW0C1StrictTape)\n"
                   "    (read quadraticW0C2StrictRemainder) (read quadraticW0C3StrictRemainder)")==1,
         "stock arm operand order")
    carry = f[key("TimeCarry")].decode()
    fold = "![.minus(.minus(c0)(c4))(.coeff10(c6)),.minus(c1)(c5)," \
        ".plus(.plus(c2)(.coeff10(c4)))(.coeff99(c6)),.plus(c3)(.coeff10(c5))]"
    need("".join(carry.split()).count(fold)==1,"stock signed radical fold")
    for i,(_,name,_,_) in enumerate(TAPES[2:]):
        ck = f[key(f"W0C{i}StrictChecked")].decode()
        scale = "(2*d)" if i<2 else "(2*d^6)"
        need(f"theorem actual_quadratic_W0_strict_c{i}_a_checked" in ck and
             f") {name}=\n      {scale}*" in ck, f"paid physical strict arm {i}")


def replay(a):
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

    def pack(row):
        n = 0
        for x in reversed(row):
            n = lim(mul(n,BIG,"packed")+x,"packed")
        return n

    def norm(row):
        return lim(sum(map(abs,row)),"scalar")

    # Each input is parsed, normed and Horner-encoded only once.
    nh = [[norm(r) for r in tape] for tape in a]
    ph = [[pack(r) for r in tape] for tape in a]
    rem = []
    for arm,pairs in enumerate(ARMS):
        raw = [[0]*WIDTH for _ in range(7)]
        nr = [0]*7
        independent = [0]*4
        for x,y in pairs:
            for l in range(4):
                for r in range(4):
                    d = l+r
                    c = raw[d]
                    for i,v in enumerate(a[x][l]):
                        for j in range(WIDTH-i):
                            c[i+j] = lim(c[i+j]+mul(v,a[y][r][j]),"scalar")
                    nr[d] = lim(nr[d]+mul(nh[x][l],nh[y][r]),"scalar")
                    h = mul(ph[x][l],ph[y][r],"packed")
                    for k,m in MONOMIALS[d]:
                        term = (h if m==1 else -h if m==-1 else mul(m,h,"packed"))
                        independent[k] = lim(independent[k]+term,"packed")
        out = [[] for _ in range(4)]
        for c0,c1,c2,c3,c4,c5,c6 in zip(*raw):
            d6 = mul(10,c6)
            coeffs = (c0-c4-d6,c1-c5,c2+mul(10,c4)+mul(99,c6),c3+mul(10,c5))
            for k,v in enumerate(coeffs):
                out[k].append(lim(v,"scalar"))
        c0,c1,c2,c3,c4,c5,c6 = nr
        left_bounds = (c0+c4+mul(10,c6),c1+c5,c2+mul(10,c4)+mul(99,c6),c3+mul(10,c5))
        for k,lo in enumerate(out):
            need(len(lo)==WIDTH,f"arm {arm} limb {k}: window size")
            need(lo[0]==0,f"arm {arm} limb {k}: literal constant head must vanish")
            delta = lim(independent[k]-pack(lo),"packed")
            need((delta & (SHIFT-1))==0,f"arm {arm} limb {k}: signed residue at B^21")
            bound = lim(left_bounds[k]+norm(lo),"scalar")
            need(bound<BIG,f"arm {arm} limb {k}: full stock expression norm guard")
        rem.append(out)
    need(obs["scalar_products"]==15024 and obs["packed_products"]==764,"exact operation ledger")
    return rem,obs


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument("--selector",action="append",choices=[SEL],required=True)
    p.add_argument("--repo",type=Path,required=True)
    p.add_argument("--symbolic",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    a = p.parse_args()
    need(a.selector==[SEL],"one fixed two-arm selector")
    out = a.out.absolute()
    need(out.parent.is_dir() and not out.exists() and not out.is_symlink(),"fresh output only")
    resource.setrlimit(resource.RLIMIT_AS,(256*1024*1024,256*1024*1024))
    f = {name:get(a.repo/name,d) for name,d in PINS.items()}
    support = get(a.symbolic,SUPPORT_SHA)
    need(len(f)==21 and sum(map(len,f.values()))+len(support)<=CAPS["total_input_bytes"],"input set/total bytes")
    check_ingress(f)
    inputs = [read_tape(f[key(file)].decode(),name,length,bits) for file,name,length,bits in TAPES]
    need(19488==RADIX*WIDTH,"time modulus shift")
    rem,obs = replay(inputs)

    def vec(matrix):
        return "!["+",\n      ".join("["+(",".join(hex(n) for n in limb))+"]" for limb in matrix)+"]"

    blob = (f"module\n\npublic import RKCert.ReviewedNative.{STEM}W0ClockJetArmsRead\n\n"
            f"@[expose] public section\n\nnamespace {NS}\n\n"
            f"def quadraticW0ClockJetArmBase : ℕ := {hex(BIG)}\n\n"
            "def quadraticW0ClockJetArmRemainder : Bool→QuadraticTimeTapes :=\n"
            f"  fun rear=>if rear then\n    {vec(rem[1])}\n  else\n    {vec(rem[0])}\n\n"
            f"end {NS}\n").encode()
    order = f"{sha(blob)}  {BASE+OUT_LEAN}\n".encode()
    receipt = json.dumps({
        "selector":SEL,"issue_commit":COMMIT,"source_pins":{**PINS,SUPPORT:SUPPORT_SHA},
        "generator_sha256":sha(Path(__file__).read_bytes()),
        "data_sha256":sha(blob),"order_sha256":sha(order),
        "arms":["p=sU+bP","q=sQ+bV"],"radix_bits":RADIX,"remainder_width":21,"carry_width":0,
        "caps":CAPS,"observed":obs,"guarded_independent_low_residues":8,"structural_head_slots_checked":8,
        "scope":"Pure checked-input two-arm certificate only. No stock output theorem, guard factor or final zero.",
    },sort_keys=True,indent=2).encode()+b"\n"
    need(len(blob)<=CAPS["data_bytes"] and len(blob)+len(order)+len(receipt)<=CAPS["total_output_bytes"],
         "output byte cap")
    out.mkdir(exist_ok=False)
    for name,raw in ((OUT_LEAN,blob),("ORDER.sha256",order),("receipt.json",receipt)):
        (out/name).write_bytes(raw)


if __name__ == "__main__":
    main()
