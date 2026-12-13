#!/usr/bin/env python3
"""One exact W=0 clock-jet right-factor pilot; radical limb 1 only."""
import argparse
import hashlib
import json
import os
import re
import resource
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
LP = PREFIX + NS
SEL = "w0-clock-jet-right-one"
SYMBOLIC_SHA = "491e8aba88c93f0f28168d667367ea04b9f887d6e7af40469b2dd1d846cc4145"
BANK = "ai-generated/research/sdirk8-w0-r2-factor-bank/"
PINS = {
    LP+"W0ClockJetSyzygy.lean": "7515f6397d8bb16f6f3fb98e6f9c0495d79e42a80cf1da24d25d39c36516d04d",
    LP+"W0R2FactorBankData.lean": "d615c91ff740a699976b5a3d683df01ae07995effc61aa0b62981a05d0c1d662",
    LP+"W0R2FactorBankChecked.lean": "40f7f0fa47adb3bbd0da3212599294fd28efe19f57590fc12a56693311725ec3",
    LP+"TimeCarry.lean": "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    LP+"W0R0CommonTargetRead.lean": "74e4d3b5f78a2947f76d6a78d1cbb4a4b1a80ad5beab955c0205514270c74143",
    LP+"W0R2TargetRead.lean": "0723bad73b8f195980fc6cdb0a3d75c7822f8a7111c4f62bebf34db214c06312",
    LP+"W0R0DenominatorPalette.lean": "0774dc0de1ae5e2ba33636d6b2437fc255c51ef51d605e0d0693c9902cb9e8ac",
    LP+"W0R2TargetPalette.lean": "1a913d8358093718a44ded270fe4529e5d7b7619abf09c389b13e689a8895b97",
    LP+"StrippedCentreData.lean": "f592b96f574b2e158a346fdb78a76d256e2d8fd2e3db453761d3d901533c19c2",
    LP+"W0TapeInput.lean": "94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
    LP+"W0I3IncidenceOpeningQuotient.lean": "a2e0c5fe3bfdf4b04a0f78be10d624575cf95bd039fe021766a6090dcf6280aa",
    LP+"W0R12HCrossOne.lean": "dc43fb2222ea8d476545eab6d012089a078f4a4864e67b4b7028a015ad72bb63",
    LP+"W0I3IncidenceFinalIntModel.lean": "97249dd62609fbaf4c9d3d263b26b4e1eaaaf67d5acd3a901a7abaa36902fea5",
    "ai-generated/lean/RKCert/ReviewedNative/ValuationMonicTimeJetModel.lean": "111677ca6c6c47df2ce3c48db0b458bff42ffd530c0c1f5ad6955049d5e8ec18",
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPackedExprEquality.lean": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "ai-generated/lean/RKCert/ReviewedNative/IntegerPolyPacking.lean": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "ai-generated/research/sdirk8-w0-r2-factor-bank/ORDER.sha256": "77c290569fcb78feadfb8790288380bf8442b8d7a5f2c9c8f7b3466f4f67ddcf",
    "ai-generated/research/sdirk8-w0-r2-factor-bank/receipt.json": "a1e7fce610a92f8b5fa3742c7a08192f4e6ebbeb7c616ff6cf7e78db125afb7c",
}
KEEP, LA, RAW, RADIX = 21, 19, 39, 832
CAPS = {"source_bytes": 65536, "input_total_bytes": 262144, "output_total_bytes": 24576,
        "scalar_products": 1969, "packed_products": 225, "exact_divisions": 0,
        "scalar_bits": 832, "packed_bits": 33000, "wall_seconds": 10, "memory_mib": 256}
B = 1 << RADIX
OBS = {"scalar_products": 0, "packed_products": 0, "exact_divisions": 0,
       "scalar_bits": 0, "packed_bits": 0}
CHECKED = "module\n\npublic import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightOneData\n\n@[expose] public section\n\n/-! One selected reduction of the literal right factor in the\nclock-jet integer model. No other limb or terminal zero is tested. -/\nnamespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace\n\ntheorem quadratic_w0_clock_jet_right_one_lengths :\n    quadraticW0ClockJetRightOneRemainder.length=21 ∧ quadraticW0ClockJetRightOneCarry.length=18 :=\n  ⟨rfl,rfl⟩\n\ntheorem quadratic_w0_clock_jet_right_one_checked :\n    quadraticW0ClockJetRightOneCheck quadraticW0ClockJetRightOneBase\n      quadraticW0ClockJetRightOneRemainder quadraticW0ClockJetRightOneCarry=true := by\n  decide\n\ntheorem quadratic_w0_clock_jet_right_one_read {R : Type*} [CommRing R] (t : R) (nil : t^21=0) :\n    IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 1)=\n      IntegerPolyRootReplay.eval quadraticW0ClockJetRightOneRemainder t :=\n  quadratic_w0_clock_jet_right_one_carry t quadraticW0ClockJetRightOneBase\n    quadraticW0ClockJetRightOneRemainder quadraticW0ClockJetRightOneCarry nil\n    quadratic_w0_clock_jet_right_one_checked\n\ntheorem quadratic_w0_clock_jet_right_one_model :\n    let t:=quadraticI3FinalIntTime 20\n    let z:=quadraticI3FinalIntRad 20\n    (quadraticW0Den:QuadraticI3FinalIntJet 20)*(quadraticW0I3IncidenceOpeningQ 21 t z 2)-\n      quadraticTapeRead t z (quadraticTapePrefix 21 quadraticW0R2AffineTape)*\n        (quadraticW0I3IncidenceOpeningQ 21 t z 0)=\n      IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 0)+\n      IntegerPolyRootReplay.eval quadraticW0ClockJetRightOneRemainder t*z+\n      IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 2)*z^2+\n      IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 3)*z^3 := by\n  let t:=quadraticI3FinalIntTime 20\n  let z:=quadraticI3FinalIntRad 20\n  have h:=quadratic_w0_clock_jet_right_factor_read t z quadratic_w0_clock_jet_int_radical\n  rw [quadratic_w0_clock_jet_right_one_read t quadratic_w0_clock_jet_int_time_nil] at h\n  exact h\n\nend RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace\n"


def need(ok, reason):
    if not ok:
        raise SystemExit(reason)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read_pin(path, h, cap=CAPS["source_bytes"]):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= cap, f"input file: {path}")
    raw = path.read_bytes()
    need(len(raw) <= cap and sha(raw) == h, f"input hash: {path}")
    return raw


def unique(items):
    out = {}
    for k, v in items:
        need(k not in out, f"duplicate receipt key: {k}")
        out[k] = v
    return out


def bound(value, kind):
    key = kind + "_bits"
    bits = abs(value).bit_length()
    need(bits <= CAPS[key], f"{kind} register cap")
    OBS[key] = max(OBS[key], bits)
    return value


def prod(x, y, kind="scalar"):
    key = kind + "_products"
    OBS[key] += 1
    need(OBS[key] <= CAPS[key], f"{kind} operation cap")
    return bound(bound(x, kind) * bound(y, kind), kind)


def compact(s):
    return "".join(s.split())


def between(s, a, b=None):
    need(s.count(a) == 1, f"definition anchor: {a}")
    rhs = s.split(a, 1)[1]
    if b is None:
        return compact(rhs.strip().splitlines()[0])
    need(rhs.count(b) == 1, f"ending anchor: {b}")
    return compact(rhs.split(b, 1)[0])


def split_top(s):
    out, stack, start = [], [], 0
    match = {"]": "[", ")": "("}
    for j, c in enumerate(s):
        if c in "[(":
            stack.append(c)
        elif c in "])":
            need(stack and match[c] == stack.pop(), "slot delimiters")
        elif c == "," and not stack:
            need(j > start, "empty slot")
            out.append(s[start:j])
            start = j+1
    need(not stack and start < len(s), "unclosed vector or trailing comma")
    return out+[s[start:]]


def vector(s, n):
    need(s.startswith("![") and s.endswith("]"), "vector wrapper")
    out = split_top(s[2:-1])
    need(len(out) == n, "vector length")
    return out


def intword(s, cap, signed=True):
    need(re.fullmatch(("-?" if signed else "")+rf"0x[0-9a-f]{{1,{(cap+3)//4}}}", s) is not None,
         "coefficient literal grammar/length")
    x = int(s, 16)
    need(abs(x).bit_length() <= cap, "coefficient literal cap")
    return bound(x, "scalar")


def idx(s, cap):
    need(re.fullmatch(r"[0-9]{1,2}",s) is not None, "palette index syntax")
    v = int(s,10)
    need(v < cap, "palette index cap")
    return v


def source_anchors(f):
    need(between(f[LP+"W0TapeInput.lean"],"def quadraticW0Den : ℕ :=")=="4*13^18","live D")
    need(between(f[LP+"W0R0DenominatorPalette.lean"],"def quadraticW0R0SmallDen : ℕ :=")=="13^30","Q₀ scale")
    need(between(f[LP+"W0R2TargetPalette.lean"],"def quadraticW0R2SmallDen : ℕ :=")=="13^29","Q₂ small scale")
    need(between(f[LP+"W0R0CommonTargetRead.lean"],
        "def quadraticW0R0SmallNumerator (i : Fin 30) (k : Fin 4) : ℤ :=",
        "def quadraticW0R0SmallTape")==
        "(quadraticStrippedCentreQ0ik).1*(13:ℤ)^(30-quadraticW0R0DenExponentik)","Q₀ stock coefficient")
    need(between(f[LP+"W0R2TargetRead.lean"],
        "def quadraticW0R2SmallNumerator (i : Fin 29) (k : Fin 4) : ℤ :=",
        "def quadraticW0R2SmallTape")==
        "(quadraticStrippedCentreQ2i.succk).1*(13:ℤ)^(29-quadraticW0R2DenExponentik)","Q₂ stock coefficient")
    need(between(f[LP+"W0R0DenominatorPalette.lean"],
        "def quadraticW0R0DenExponent (j : Fin 30) (k : Fin 4) : ℕ :=",
        "theorem quadratic_w0_r0_den_palette_read")==
        "(quadraticW0R0DenIndexjk).val+1","Q₀ rank direction")
    need(between(f[LP+"W0R2TargetPalette.lean"],
        "def quadraticW0R2DenExponent (i : Fin 29) (k : Fin 4) : ℕ :=",
        "theorem quadratic_w0_r2_original_zero")==
        "(quadraticW0R2DenIndexik).val+1","Q₂ rank direction")
    need(between(f[LP+"TimeCarry.lean"],"def quadraticTapeProductExpr (p q : QuadraticTimeTapes) : Fin 4→Expr :=",
        "def quadraticTapeCarryCheck")==
        "letc:=quadraticRawTapeProductpq![.minus(.minus(c0)(c4))(.coeff10(c6)),.minus(c1)(c5),"
        ".plus(.plus(c2)(.coeff10(c4)))(.coeff99(c6)),.plus(c3)(.coeff10(c5))]","stock radical fold")
    need(between(f[LP+"W0I3IncidenceOpeningQuotient.lean"],
        "def quadraticW0I3IncidenceOpeningQ {R : Type*} [CommRing R] (width : ℕ) (t z : R) : Fin 3→R :=",
        "def quadraticI3IncidenceOpeningDeck")==
        "![quadraticTapeReadtz(quadraticTapePrefixwidthquadraticW0R0SmallTape),"
        "13*quadraticTapeReadtz(quadraticTapePrefixwidthquadraticW0R1SmallTape),"
        "13*quadraticTapeReadtz(quadraticTapePrefixwidthquadraticW0R2SmallTape)]","live Q₂ factor")


def inputs(f):
    bank = json.loads(f[BANK+"receipt.json"], object_pairs_hook=unique)
    dpath = LP+"W0R2FactorBankData.lean"
    need(f[BANK+"ORDER.sha256"]==f"{PINS[dpath]}  {dpath}\n"
         and bank["lean_sha256"]==PINS[dpath] and bank["order_sha256"]==PINS[BANK+"ORDER.sha256"]
         and bank["selector"]=="w0-r2-linear-factor-bank" and bank["literal_dimensions"]["affine"]==[4,LA]
         and bank["output_coefficient_bits"][0]==290 and bank["affine"]=="3D-P1"
         and "theorem quadratic_w0_r2_affine_literal_eq :" in f[LP+"W0R2FactorBankChecked.lean"],
         "paid affine receipt binding")
    aff_s = between(f[dpath],"def quadraticW0R2AffineLiteral : QuadraticTimeTapes :=",
                    "def quadraticW0R2Guard29Literal")
    aff = []
    for row in vector(aff_s,4):
        need(row.startswith("[") and row.endswith("]"), "affine row wrapper")
        entries = row[1:-1].split(",")
        need(len(entries)==LA,"affine time width")
        aff.append([intword(a,290) for a in entries])

    pa = f[LP+"W0R0DenominatorPalette.lean"]
    pb = f[LP+"W0R2TargetPalette.lean"]
    palette = [intword(a,116,False) for a in vector(
        between(pa,"def quadraticW0R0DenPalette : Fin 30→ℕ :=","def quadraticW0R0DenIndex"),30)]
    idx0 = vector(between(pa,"def quadraticW0R0DenIndex : Fin 30→Fin 4→Fin 30 :=",
                                  "def quadraticW0R0DenExponent"),30)
    idx2 = vector(between(pb,"def quadraticW0R2DenIndex : Fin 29→Fin 4→Fin 29 :=",
                                  "def quadraticW0R2DenExponent"),29)
    Q = vector(between(f[LP+"StrippedCentreData.lean"],
        "def quadraticStrippedCentreQ : Fin 3 → Fin 30 → Fin 4 → ℤ × ℕ :=",
        "end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace"),3)
    q0, q2 = vector(Q[0],30), vector(Q[2],30)
    need(q2[0]=="![(0x0,0x1),(0x0,0x1),(0x0,0x1),(0x0,0x1)]","structural q2 zero")
    pow13 = [1]
    for _ in range(30):
        pow13.append(prod(13,pow13[-1]))
    need(pow13[1:]==palette,"power palette disagrees with literal")
    d = prod(4,pow13[18])
    need(d==bank["D"] and d.bit_length()<=76,"paid affine live D mismatch")
    d13 = prod(d,13)
    need(d13.bit_length()<=80,"affine output multiplier bound")

    def scaled(token, rank, exponent, where):
        parts = re.fullmatch(r"\((-?0x[0-9a-f]+),(0x[0-9a-f]+)\)",token)
        need(parts is not None, f"fraction grammar: {where}")
        n, den = intword(parts[1],392), intword(parts[2],116,False)
        e = rank+1
        need(e<=exponent and den==palette[rank] and den==pow13[e], f"fraction denominator: {where}")
        value = prod(n,pow13[exponent-e])
        need(abs(value).bit_length()<=512, f"selected tape input bit cap: {where}")
        need(prod(value,den)==prod(n,pow13[exponent]),f"independent rational equality: {where}")
        return value

    Q0 = [[] for _ in range(4)]
    Q2 = []
    for t in range(KEEP):
        row0 = vector(q0[t],4)
        row2 = vector(q2[t+1],4)
        ranks0 = [idx(x,30) for x in vector(idx0[t],4)]
        rank2 = idx(vector(idx2[t],4)[1],29)
        for j in range(4):
            Q0[j].append(scaled(row0[j],ranks0[j],30,("Q0",t,j)))
        Q2.append(scaled(row2[1],rank2,29,("Q2small",t,1)))
    return aff,Q0,Q2,d13


def horner(a):
    acc = 0
    for n in reversed(a):
        acc=bound(prod(acc,B,"packed")+n,"packed")
    return acc


def replay(A,Q0,Q2,d13):
    result = [0]*RAW
    for l in range(4):
        for r in range(4):
            j = l+r
            if j not in (1,5):
                continue
            for ia,a in enumerate(A[l]):
                for iq,b in enumerate(Q0[r]):
                    v=prod(a,b)
                    result[ia+iq]=bound(result[ia+iq]+(v if j==5 else -v),"scalar")
    for i,v in enumerate(Q2):
        result[i]=bound(result[i]+prod(d13,v),"scalar")
    ar, qr = [horner(row) for row in A], [horner(row) for row in Q0]
    packed = prod(d13,horner(Q2),"packed")
    for l,r,sign in ((0,1,-1),(1,0,-1),(2,3,1),(3,2,1)):
        term=prod(ar[l],qr[r],"packed")
        packed=bound(packed+term if sign==1 else packed-term,"packed")
    need(packed==horner(result),"independent signed packed equality")
    def norm(p): return bound(sum(map(abs,p)),"scalar")
    a,q = [norm(row) for row in A], [norm(row) for row in Q0]
    bound_expr=bound(prod(d13,norm(Q2))+prod(a[0],q[1])+prod(a[1],q[0])+
                     prod(a[2],q[3])+prod(a[3],q[2]),"scalar")
    low,hi = result[:KEEP],result[KEEP:]
    need(len(low)==21 and len(hi)==18 and bound_expr+norm(low)+norm(hi)<B,
         "stock separation bound or fixed low/high shape")
    need(tuple(OBS[k] for k in ("scalar_products","packed_products","exact_divisions"))==
         (1969,225,0),"exact one-selector operation ledger")
    return low,hi,bound_expr


def result_sources(lo, hi):
    def row(xs): return "["+",".join(hex(x) for x in xs)+"]"
    prefix = "quadraticW0ClockJetRightOne"
    mod = "module\n\npublic import RKCert.ReviewedNative."+NS+"W0ClockJetRightRead\n\n"
    mod += "@[expose] public section\n\n"
    scope = "RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace"
    mod += "namespace "+scope+"\nopen IntegerPolyRootReplay (ZP)\n\n"
    mod += f"def {prefix}Base : ℕ := {hex(B)}\n"
    mod += f"def {prefix}Remainder : ZP := {row(lo)}\n"
    mod += f"def {prefix}Carry : ZP := {row(hi)}\n\nend {scope}\n"
    return {NS+"W0ClockJetRightOneData.lean":mod.encode("utf-8"),
            NS+"W0ClockJetRightOneChecked.lean":CHECKED.encode("utf-8")}


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument("--selector", action="append", choices=(SEL,), required=True)
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--symbolic", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    need(a.selector==[SEL],"one fixed selector, no combined or repeated selector")
    need(a.repo.is_absolute() and a.repo.is_dir(),"absolute repo root")
    need(a.symbolic.is_absolute(),"absolute reviewed symbolic source path")
    need(a.out.is_absolute() and a.out.parent.is_dir() and not a.out.parent.is_symlink()
         and not os.path.lexists(a.out),"isolated absent output required")
    needs = CAPS["memory_mib"]*(1<<20)
    resource.setrlimit(resource.RLIMIT_AS,(needs,needs))
    resource.setrlimit(resource.RLIMIT_CPU,(CAPS["wall_seconds"],CAPS["wall_seconds"]))
    need(len(PINS)==18, "fixed stock pin count")
    raw = {p:read_pin(a.repo/p,h) for p,h in PINS.items()}
    sym = read_pin(a.symbolic,SYMBOLIC_SHA)
    count = len(sym)+sum(map(len,raw.values()))
    need(count<=CAPS["input_total_bytes"], "aggregate pin bytes")
    f = {p:s.decode("utf-8") for p,s in raw.items()}
    source_anchors(f)
    lo,hi,norm = replay(*inputs(f))
    files = result_sources(lo,hi)
    order = "".join(f"{sha(s)}  {PREFIX}{p}\n" for p,s in files.items()).encode("utf-8")
    receipt = {"schema":"sdirk8-w0-clock-jet-right-one-v1","selector":SEL,
        "generator_sha256":sha(Path(__file__).read_bytes()),"symbolic_sha256":SYMBOLIC_SHA,
        "pins":PINS,"input_bytes":count,"observed":OBS,"caps":CAPS,
        "independent_fraction_checks":105,"radical_limb":1,"width_split":[21,18],
        "stock_norm_expression_bits":norm.bit_length(),"radix_bits":RADIX,
        "lean_sha256":{p:sha(s) for p,s in files.items()},"order_sha256":sha(order),
        "scope":"Only d*Q2[1] minus affine times Q0, independently evaluated by signed convolution and radix. No Lean or other limb, no terminal fit."}
    files["ORDER.sha256"]=order
    files["receipt.json"]=(json.dumps(receipt,sort_keys=True,indent=2)+"\n").encode("utf-8")
    need(sum(map(len,files.values()))<=CAPS["output_total_bytes"],"output bytes")
    a.out.mkdir()
    for p,s in files.items():
        (a.out/p).write_bytes(s)


if __name__ == "__main__":
    main()
