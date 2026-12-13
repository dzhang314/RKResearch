#!/usr/bin/env python3
"""Materialize only the two linear W=0 clock-jet factors, at width 21."""
import argparse
import hashlib
import json
import re
import resource
from pathlib import Path

SEL = "w0-clock-jet-linear"
INGRESS = "88dfd076413a0d1a3f3f54be7cac4b1fdffbb375"
BASE = "ai-generated/lean/RKCert/ReviewedNative/"
STEM = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
NS = "RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace"
SUPPORT = BASE + STEM + "W0ClockJetLinearRead.lean"
SUPPORT_SHA = "21b37de043c0d3f8ebe896feb38e455e95d7007e8b5294be1096b971ee175b49"
OUT_LEAN = STEM + "W0ClockJetLinearData.lean"
PINS = {
    BASE+"IntegerPolyRootReplay.lean": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    BASE+STEM+"TimeCarry.lean": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    BASE+STEM+"R0StrictBank.lean": "bd21ac05f1914003cec83582e6ee7eb02481e38ab169aa109d676fe84547790e",
    BASE+STEM+"StrippedCentreData.lean": "f592b96f574b2e158a346fdb78a76d256e2d8fd2e3db453761d3d901533c19c2",
    BASE+STEM+"W0R0DenominatorPalette.lean": "0774dc0de1ae5e2ba33636d6b2437fc255c51ef51d605e0d0693c9902cb9e8ac",
    BASE+STEM+"W0R0CommonTargetRead.lean": "74e4d3b5f78a2947f76d6a78d1cbb4a4b1a80ad5beab955c0205514270c74143",
    BASE+STEM+"W0R1TargetPalette.lean": "6cd6be32ff46be1d05b634ab1ee2cfb303b7ea21ee629a3c50f5d6cabf42dc17",
    BASE+STEM+"W0R1TargetRead.lean": "76ec1f73ba102c08d9b9cb1e188574387d3c3d1b8359732aa14c44e9d429d610",
    BASE+STEM+"W0R2TargetPalette.lean": "1a913d8358093718a44ded270fe4529e5d7b7619abf09c389b13e689a8895b97",
    BASE+STEM+"W0R12HCrossOne.lean": "dc43fb2222ea8d476545eab6d012089a078f4a4864e67b4b7028a015ad72bb63",
    BASE+STEM+"W0I3IncidenceOpeningQuotient.lean": "a2e0c5fe3bfdf4b04a0f78be10d624575cf95bd039fe021766a6090dcf6280aa",
    BASE+STEM+"W0ClockJetSyzygy.lean": "7515f6397d8bb16f6f3fb98e6f9c0495d79e42a80cf1da24d25d39c36516d04d",
}
W = 21
CAPS = dict(source_bytes=65536, total_input_bytes=262144, total_output_bytes=32768,
            scalar_products=1479, scalar_bits=512, packed_products=0, exact_divisions=0,
            wall_seconds=10, memory_mib=256)


def need(ok, text):
    if not ok:
        raise SystemExit(text)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def ingress(path, expected):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= CAPS["source_bytes"],
         f"input path/size: {path}")
    raw = path.read_bytes()
    need(len(raw) <= CAPS["source_bytes"] and sha(raw) == expected, f"input hash: {path}")
    return raw


def body(text, start, end=None):
    need(text.count(start) == 1, f"start anchor: {start}")
    tail = text.split(start, 1)[1]
    if end is None:
        return "".join(tail.strip().splitlines()[0].split())
    need(tail.count(end) == 1, f"end anchor: {end}")
    return "".join(tail.split(end, 1)[0].split())


def vec(text, n):
    need(text.startswith("![") and text.endswith("]"), "vector wrapper")
    fields, stack, start = [], [], 2
    match = {")": "(", "]": "["}
    for i in range(2, len(text)-1):
        c = text[i]
        if c in "([":
            stack.append(c)
        elif c in ")]":
            need(stack and stack.pop() == match[c], "vector delimiter")
        elif c == "," and not stack:
            need(i > start, "empty field")
            fields.append(text[start:i])
            start = i+1
    need(not stack and start < len(text)-1, "unclosed vector/trailing comma")
    fields.append(text[start:-1])
    need(len(fields) == n, "vector width")
    return fields


def check_anchors(s):
    p0, p1, p2 = s("W0R0DenominatorPalette"), s("W0R1TargetPalette"), s("W0R2TargetPalette")
    need(body(p0, "def quadraticW0R0SmallDen : ℕ :=") == "13^30" and
         body(p1, "def quadraticW0R1SmallDen : ℕ :=") == "quadraticW0R2SmallDen" and
         body(p2, "def quadraticW0R2SmallDen : ℕ :=") == "13^29", "opening denominator scales")
    need(body(p0, "def quadraticW0R0DenExponent (j : Fin 30) (k : Fin 4) : ℕ :=",
              "theorem quadratic_w0_r0_den_palette_read") == "(quadraticW0R0DenIndexjk).val+1" and
         body(p1, "def quadraticW0R1DenExponent (i : Fin 29) (k : Fin 4) : ℕ :=",
              "theorem quadratic_w0_r1_original_zero") == "(quadraticW0R1DenIndexik).val+1",
         "opening palette ranks")
    for r, name, a, b, n in ((0, "W0R0CommonTargetRead", 30, "", 30),
                              (1, "W0R1TargetRead", 29, ".succ", 29)):
        pre = "quadraticW0R"+str(r)+"Small"
        need(body(s(name),f"def {pre}Numerator (i : Fin {a}) (k : Fin 4) : ℤ :=",
                  f"def {pre}Tape") ==
             f"(quadraticStrippedCentreQ{r}i{b}k).1*(13:ℤ)^({n}-quadraticW0R{r}DenExponentik)",
             f"stock scaled numerator Q{r}")
        end = "def quadraticW0R0ShiftedSmallTape" if r == 0 else "theorem quadratic_w0_r1_small_tape_length"
        need(body(s(name),f"def {pre}Tape : QuadraticTimeTapes :=",end) ==
             f"funk=>List.ofFn(funi=>{pre}Numeratorik)", f"stock source tape Q{r}")
    need(body(s("W0R12HCrossOne"),"def quadraticTapePrefix (width : ℕ) (p : QuadraticTimeTapes) : QuadraticTimeTapes :=",
              "def quadraticCrossWidthLimbCheck") == "funi=>(pi).takewidth","physical prefix")
    need(body(s("W0I3IncidenceOpeningQuotient"),
              "def quadraticW0I3IncidenceOpeningQ {R : Type*} [CommRing R] (width : ℕ) (t z : R) : Fin 3→R :=",
              "def quadraticI3IncidenceOpeningDeck") ==
         "![quadraticTapeReadtz(quadraticTapePrefixwidthquadraticW0R0SmallTape),"
         "13*quadraticTapeReadtz(quadraticTapePrefixwidthquadraticW0R1SmallTape),"
         "13*quadraticTapeReadtz(quadraticTapePrefixwidthquadraticW0R2SmallTape)]", "live Q0/Q1 opening")
    src = s("W0ClockJetSyzygy")
    need(src.count("  let s:=(12+4*o)*q₀\n  let b:=2*q₁-(4-o)*q₀\n") == 1, "actual s,b signs")


def replay(s):
    peak, count = 0, 0

    def lim(x, where, cap=CAPS["scalar_bits"]):
        nonlocal peak
        bits = abs(x).bit_length()
        need(bits <= cap, f"scalar register/{where}")
        peak = max(peak,bits)
        return x

    def mul(x, y):
        nonlocal count
        count += 1
        need(count <= CAPS["scalar_products"], "scalar product cap")
        return lim(lim(x,"operand")*lim(y,"operand"),"product")

    def word(x, bits, signed=True):
        need(re.fullmatch(("-?" if signed else "") + rf"0x[0-9a-f]{{1,{(bits+3)//4}}}",x),
             "source numeral grammar")
        return lim(int(x,16),"source literal",bits)

    def rank(x,n):
        need(re.fullmatch(r"[0-9]{1,2}",x), "denominator rank grammar")
        out = int(x,10)
        need(out < n, "denominator rank out of range")
        return out

    pa, pb = s("W0R0DenominatorPalette"), s("W0R1TargetPalette")
    palette = vec(body(pa,"def quadraticW0R0DenPalette : Fin 30→ℕ :=","def quadraticW0R0DenIndex"),30)
    idx0 = vec(body(pa,"def quadraticW0R0DenIndex : Fin 30→Fin 4→Fin 30 :=","def quadraticW0R0DenExponent"),30)
    idx1 = vec(body(pb,"def quadraticW0R1DenIndex : Fin 29→Fin 4→Fin 29 :=","def quadraticW0R1DenExponent"),29)
    refs = vec(body(s("StrippedCentreData"),
        "def quadraticStrippedCentreQ : Fin 3 → Fin 30 → Fin 4 → ℤ × ℕ :=",f"end {NS}"),3)
    r0, r1 = vec(refs[0],30), vec(refs[1],30)
    need(r1[0] == "![(0x0,0x1),(0x0,0x1),(0x0,0x1),(0x0,0x1)]", "structural Q1 constant row")
    p13 = [1]
    for d in palette:
        p13.append(mul(13,p13[-1]))
        need(p13[-1]==word(d,116,False), "literal 13-power ladder")

    def lift(token, i, n, where):
        m = re.fullmatch(r"\((-?0x[0-9a-f]+),(0x[0-9a-f]+)\)",token)
        need(m is not None, f"opening tuple grammar {where}")
        num, den = word(m[1],280), word(m[2],116,False)
        e = rank(i,n)+1
        need(den==p13[e],f"exact positive denominator {where}")
        a = lim(mul(num,p13[n-e]),f"scaled {where}",396)
        need(mul(a,den)==mul(num,p13[n]),f"independent rational lift {where}")
        return a

    def step_z(a):
        return [-a[3],a[0],lim(a[1]+mul(10,a[3]),"companion"),a[2]]

    rows, alts = [[],[]], 0
    for j in range(W):
        n0, n1 = vec(r0[j],4), vec(r1[j+1],4)
        i0, i1 = vec(idx0[j],4), vec(idx1[j],4)
        a = [lift(n0[k],i0[k],30,("Q0",j,k)) for k in range(4)]
        b = [lift(n1[k],i1[k],29,("Q1-small",j,k)) for k in range(4)]
        o = [lim(x,"omega") for x in [-a[1]-a[3],-mul(9,a[0])-a[2],a[1]+mul(9,a[3]),a[0]+a[2]]]
        S = [lim(mul(12,x)+mul(4,y),"S output",402) for x,y in zip(a,o)]
        B = [lim(mul(26,x)-mul(4,y)+v,"B output",402) for x,y,v in zip(b,a,o)]
        z1 = step_z(a)
        z3 = step_z(step_z(z1))
        om = [lim(x-mul(9,y),"independent omega") for x,y in zip(z3,z1)]
        ss = [mul(4,lim(mul(3,x)+y,"independent S input")) for x,y in zip(a,om)]
        bb = [lim(mul(2,lim(mul(13,x)-mul(2,y),"independent B input"))+v,"independent B")
              for x,y,v in zip(b,a,om)]
        need(S==ss and B==bb, f"independent companion/matrix disagreement: t^{j}")
        alts += 8
        rows[0].append(S)
        rows[1].append(B)
    need(count==1479 and alts==168,"operation/comparison ledger")
    return [list(zip(*m)) for m in rows], {
        "scalar_products":count, "packed_products":0, "exact_divisions":0, "peak_scalar_bits":peak,
        "denominator_rank_checks":168, "rational_lift_checks":168, "companion_output_checks":alts,
    }


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument("--selector",action="append",choices=[SEL],required=True)
    p.add_argument("--repo",type=Path,required=True)
    p.add_argument("--symbolic",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    a = p.parse_args()
    need(a.selector==[SEL], "one fixed selector")
    a.out = a.out.absolute()
    need(a.out.parent.is_dir() and not a.out.exists() and not a.out.is_symlink(), "fresh output only")
    resource.setrlimit(resource.RLIMIT_AS,(256*1024*1024,256*1024*1024))
    sources = {name:ingress(a.repo/name,d) for name,d in PINS.items()}
    support = ingress(a.symbolic,SUPPORT_SHA)
    need(len(PINS)==12 and sum(map(len,sources.values()))+len(support)<=CAPS["total_input_bytes"],
         "input set/total byte cap")
    def s(name):
        return sources[BASE+STEM+name+".lean"].decode()
    check_anchors(s)
    rows, stats = replay(s)

    def lean_vec(ls):
        return "!["+ ",\n    ".join("["+(",".join(hex(c) for c in limb))+"]" for limb in ls)+"]"

    need(all(len(p)==4 and all(len(limb)==21 for limb in p) for p in rows), "output tape extent")
    blob = (f"module\n\npublic import RKCert.ReviewedNative.{STEM}W0ClockJetLinearRead\n\n"
            f"@[expose] public section\n\nnamespace {NS}\n\n"
            f"def quadraticW0ClockJetSLiteral : QuadraticTimeTapes :=\n  {lean_vec(rows[0])}\n\n"
            f"def quadraticW0ClockJetBLiteral : QuadraticTimeTapes :=\n  {lean_vec(rows[1])}\n\n"
            f"end {NS}\n").encode()
    order = f"{sha(blob)}  {BASE+OUT_LEAN}\n".encode()
    receipt = json.dumps({
        "selector":SEL,"issue_commit":INGRESS,"source_pins":{**PINS, SUPPORT:SUPPORT_SHA},
        "generator_sha256":sha(Path(__file__).read_bytes()),"data_sha256":sha(blob),
        "order_sha256":sha(order),"dimensions":{"s":[4,W],"b":[4,W]},
        "max_output_coefficient_bits":[max(abs(x).bit_length() for l in mat for x in l) for mat in rows],
        "caps":CAPS,"checks":stats,
        "scope":"Pure literal S and B only; no stock checked theorem, time product, other factor, or terminal zero.",
    },sort_keys=True,indent=2).encode()+b"\n"
    need(len(blob)+len(order)+len(receipt)<=CAPS["total_output_bytes"], "output byte cap")
    a.out.mkdir(exist_ok=False)
    for name,raw in ((OUT_LEAN,blob),("ORDER.sha256",order),("receipt.json",receipt)):
        (a.out/name).write_bytes(raw)


if __name__ == "__main__":
    main()
