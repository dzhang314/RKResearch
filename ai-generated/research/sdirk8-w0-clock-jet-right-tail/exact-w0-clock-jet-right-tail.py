#!/usr/bin/env python3
"""Only the three unpaid radical limbs of the literal W=0 right factor."""
import argparse
import hashlib
import importlib.machinery
import importlib.util
import json
import os
import re
import resource
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
LP = PREFIX + NS
SELECTOR = "w0-clock-jet-right-tail"
ARCHIVE = "ai-generated/research/sdirk8-w0-clock-jet-right-one/"
PILOT = ARCHIVE+"exact-w0-clock-jet-right-one.py"
RECEIPT = ARCHIVE+"receipt.json"
ORDER = ARCHIVE+"ORDER.sha256"
SUPPORT_SHA = "b04f617db841d3e244072e6db72c284d1c77078084206cdb69696f451e48206b"
PAID = {
    PILOT: "db0846dbb10e30dd38a0c30ad574154181729f1e70978249fff9fb981ebbb16a",
    RECEIPT: "f3ac4d009579aa50289f28ea4c2caf1d1773ab016cf22e0d1a3b60f750fe7453",
    ORDER: "a8a499c1968226715df186fc9bbfdf60191b4e41f0ba586358f050d85c31472e",
    ARCHIVE+"SYMBOLIC.sha256": "812a6d44dcf48d139ae36f34a743157b5bebc19a68690a51a20c976603675205",
    LP+"W0ClockJetRightRead.lean": "491e8aba88c93f0f28168d667367ea04b9f887d6e7af40469b2dd1d846cc4145",
    LP+"W0ClockJetRightOneData.lean": "5a3dce47a2a81265f712c3dac7ca5b8ff3fb5cf02191dead05dc4ce83d38bfa6",
    LP+"W0ClockJetRightOneChecked.lean": "c48579bf723e9df107de5b5c8c5fc9013687e61294153a31192bbe91766b04cf",
}
TAIL = (0,2,3)
LABEL = {0:"Zero",2:"Two",3:"Three"}
POWERS = (0,2,3,4,5,6)
FOLD = {0:((0,1),(4,-1),(6,-10)),2:((2,1),(4,10),(6,99)),3:((3,1),(5,10))}
PACKED_STENCIL = {
    0: ((0,0,1),(1,3,-1),(2,2,-1),(3,1,-1),(3,3,-10)),
    2: ((0,2,1),(1,1,1),(2,0,1),(1,3,10),(2,2,10),(3,1,10),(3,3,99)),
    3: ((0,3,1),(1,2,1),(2,1,1),(3,0,1),(2,3,10),(3,2,10)),
}
CAPS = {"source_bytes":65536,"input_total_bytes":262144,"output_total_bytes":49152,
        "scalar_products":6299,"packed_products":364,"exact_divisions":0,
        "scalar_bits":832,"packed_bits":33000,"wall_seconds":10,"memory_mib":256}
TEMPLATES = {"SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightZeroChecked.lean":"module\n\npublic import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightTailData\n\n@[expose] public section\n\n/-! One closed clock-jet right-factor comparison, radical limb 0. -/\nnamespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace\n\ntheorem quadratic_w0_clock_jet_right_zero_lengths :\n    quadraticW0ClockJetRightZeroRemainder.length=21 ∧ quadraticW0ClockJetRightZeroCarry.length=18 :=\n  ⟨rfl,rfl⟩\n\ntheorem quadratic_w0_clock_jet_right_zero_checked :\n    quadraticW0ClockJetRightTailCheck 0 quadraticW0ClockJetRightOneBase\n      quadraticW0ClockJetRightZeroRemainder quadraticW0ClockJetRightZeroCarry=true := by\n  decide\n\ntheorem quadratic_w0_clock_jet_right_zero_read {R : Type*} [CommRing R] (t : R) (nil : t^21=0) :\n    IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 0)=\n      IntegerPolyRootReplay.eval quadraticW0ClockJetRightZeroRemainder t :=\n  quadratic_w0_clock_jet_right_tail_carry t 0 quadraticW0ClockJetRightOneBase\n    quadraticW0ClockJetRightZeroRemainder quadraticW0ClockJetRightZeroCarry nil\n    quadratic_w0_clock_jet_right_zero_checked\n\nend RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace\n","SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightTwoChecked.lean":"module\n\npublic import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightTailData\n\n@[expose] public section\n\n/-! One closed clock-jet right-factor comparison, radical limb 2. -/\nnamespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace\n\ntheorem quadratic_w0_clock_jet_right_two_lengths :\n    quadraticW0ClockJetRightTwoRemainder.length=21 ∧ quadraticW0ClockJetRightTwoCarry.length=18 :=\n  ⟨rfl,rfl⟩\n\ntheorem quadratic_w0_clock_jet_right_two_checked :\n    quadraticW0ClockJetRightTailCheck 1 quadraticW0ClockJetRightOneBase\n      quadraticW0ClockJetRightTwoRemainder quadraticW0ClockJetRightTwoCarry=true := by\n  decide\n\ntheorem quadratic_w0_clock_jet_right_two_read {R : Type*} [CommRing R] (t : R) (nil : t^21=0) :\n    IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 2)=\n      IntegerPolyRootReplay.eval quadraticW0ClockJetRightTwoRemainder t :=\n  quadratic_w0_clock_jet_right_tail_carry t 1 quadraticW0ClockJetRightOneBase\n    quadraticW0ClockJetRightTwoRemainder quadraticW0ClockJetRightTwoCarry nil\n    quadratic_w0_clock_jet_right_two_checked\n\nend RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace\n","SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightThreeChecked.lean":"module\n\npublic import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightTailData\n\n@[expose] public section\n\n/-! One closed clock-jet right-factor comparison, radical limb 3. -/\nnamespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace\n\ntheorem quadratic_w0_clock_jet_right_three_lengths :\n    quadraticW0ClockJetRightThreeRemainder.length=21 ∧ quadraticW0ClockJetRightThreeCarry.length=18 :=\n  ⟨rfl,rfl⟩\n\ntheorem quadratic_w0_clock_jet_right_three_checked :\n    quadraticW0ClockJetRightTailCheck 2 quadraticW0ClockJetRightOneBase\n      quadraticW0ClockJetRightThreeRemainder quadraticW0ClockJetRightThreeCarry=true := by\n  decide\n\ntheorem quadratic_w0_clock_jet_right_three_read {R : Type*} [CommRing R] (t : R) (nil : t^21=0) :\n    IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 3)=\n      IntegerPolyRootReplay.eval quadraticW0ClockJetRightThreeRemainder t :=\n  quadratic_w0_clock_jet_right_tail_carry t 2 quadraticW0ClockJetRightOneBase\n    quadraticW0ClockJetRightThreeRemainder quadraticW0ClockJetRightThreeCarry nil\n    quadratic_w0_clock_jet_right_three_checked\n\nend RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace\n","SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightChecked.lean":"module\n\npublic import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightOneChecked\npublic import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightZeroChecked\npublic import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightTwoChecked\npublic import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightThreeChecked\nimport Mathlib.Tactic.FinCases\n\n@[expose] public section\n\n/-! Assemble the four checked reads of the literal clock-jet right factor.\nThis does not compute any other factor or the terminal zero. -/\nnamespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace\n\ndef quadraticW0ClockJetRightCheckedTape : QuadraticTimeTapes :=\n  ![quadraticW0ClockJetRightZeroRemainder,quadraticW0ClockJetRightOneRemainder,\n    quadraticW0ClockJetRightTwoRemainder,quadraticW0ClockJetRightThreeRemainder]\n\ntheorem quadratic_w0_clock_jet_right_tape_length (j : Fin 4) :\n    (quadraticW0ClockJetRightCheckedTape j).length=21 := by\n  fin_cases j\n  · exact quadratic_w0_clock_jet_right_zero_lengths.1\n  · exact quadratic_w0_clock_jet_right_one_lengths.1\n  · exact quadratic_w0_clock_jet_right_two_lengths.1\n  · exact quadratic_w0_clock_jet_right_three_lengths.1\n\ntheorem quadratic_w0_clock_jet_right_tape_read {R : Type*} [CommRing R] (t z : R)\n    (rel : z^4=10*z^2-1) (nil : t^21=0) :\n    (quadraticW0Den:R)*(quadraticW0I3IncidenceOpeningQ 21 t z 2)-\n      quadraticTapeRead t z (quadraticTapePrefix 21 quadraticW0R2AffineTape)*\n        (quadraticW0I3IncidenceOpeningQ 21 t z 0)=\n      quadraticTapeRead t z quadraticW0ClockJetRightCheckedTape := by\n  have h:=quadratic_w0_clock_jet_right_factor_read t z rel\n  rw [quadratic_w0_clock_jet_right_zero_read t nil,quadratic_w0_clock_jet_right_one_read t nil,\n    quadratic_w0_clock_jet_right_two_read t nil,quadratic_w0_clock_jet_right_three_read t nil] at h\n  exact h\n\ntheorem quadratic_w0_clock_jet_right_model :\n    let t:=quadraticI3FinalIntTime 20\n    let z:=quadraticI3FinalIntRad 20\n    (quadraticW0Den:QuadraticI3FinalIntJet 20)*(quadraticW0I3IncidenceOpeningQ 21 t z 2)-\n      quadraticTapeRead t z (quadraticTapePrefix 21 quadraticW0R2AffineTape)*\n        (quadraticW0I3IncidenceOpeningQ 21 t z 0)=\n      quadraticTapeRead t z quadraticW0ClockJetRightCheckedTape :=\n  quadratic_w0_clock_jet_right_tape_read (quadraticI3FinalIntTime 20) (quadraticI3FinalIntRad 20)\n    quadratic_w0_clock_jet_int_radical quadratic_w0_clock_jet_int_time_nil\n\nend RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace\n"}


def need(ok,reason):
    if not ok:
        raise SystemExit(reason)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path,digest,cap=65536):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=cap,f"input shape: {path}")
    raw=path.read_bytes()
    need(len(raw)<=cap and sha(raw)==digest,f"input hash: {path}")
    return raw


class PinnedSource(importlib.machinery.SourceFileLoader):
    """Ordinary source import of already authenticated bytes; no pyc."""
    def __init__(self, name, path, raw):
        super().__init__(name,str(path))
        self.raw=raw

    def path_stats(self,path):
        raise OSError(path)

    def get_data(self,path):
        if path!=self.path:
            raise OSError(path)
        return self.raw


def parser_from_pilot(repo,paid):
    raw=paid[PILOT]
    need(raw.endswith(b'if __name__ == "__main__":\n    main()\n'),"immutable pilot main guard")
    name="_rk_locked_clock_jet_right_one_shared"
    loader=PinnedSource(name,repo/PILOT,raw)
    spec=importlib.util.spec_from_loader(name,loader)
    h=importlib.util.module_from_spec(spec)
    loader.exec_module(h)
    need(h.__name__==name and h.SEL=="w0-clock-jet-right-one" and h.NS==NS and h.PREFIX==PREFIX and
         (h.KEEP,h.LA,h.RAW,h.RADIX)==(21,19,39,832) and not any(h.OBS.values()) and
         len(h.PINS)==18 and not set(h.PINS).intersection(PAID),"old parser ingress")
    receipt=json.loads(paid[RECEIPT],object_pairs_hook=h.unique)
    need(receipt["generator_sha256"]==PAID[PILOT] and receipt["symbolic_sha256"]==
         PAID[LP+"W0ClockJetRightRead.lean"]==h.SYMBOLIC_SHA and receipt["pins"]==h.PINS and
         receipt["radical_limb"]==1 and receipt["width_split"]==[21,18] and
         receipt["radix_bits"]==832 and receipt["order_sha256"]==PAID[ORDER],
         "paid pilot receipt")
    names=[NS+"W0ClockJetRightOne"+s+".lean" for s in ("Data","Checked")]
    expected={n:PAID[PREFIX+n] for n in names}
    need(receipt["lean_sha256"]==expected and paid[ORDER]==
         "".join(f"{expected[n]}  {PREFIX}{n}\n" for n in names).encode("utf-8"),
         "paid pilot outputs")
    proof=LP+"W0ClockJetRightRead.lean"
    need(paid[ARCHIVE+"SYMBOLIC.sha256"]==f"{PAID[proof]}  {proof}\n".encode("utf-8"),
         "paid symbolic source order")
    h.CAPS=dict(CAPS)
    return h


def shared_inputs(h,f):
    # Use the same grammar and canonical anchors; this decoder does not call
    # the optional paid inputs(), replay(), result_sources(), or main().
    h.source_anchors(f)
    bf=h.BANK
    bank=json.loads(f[bf+"receipt.json"],object_pairs_hook=h.unique)
    dpath=LP+"W0R2FactorBankData.lean"
    need(f[bf+"ORDER.sha256"]==f"{h.PINS[dpath]}  {dpath}\n" and
         bank["lean_sha256"]==h.PINS[dpath] and bank["order_sha256"]==h.PINS[bf+"ORDER.sha256"] and
         bank["selector"]=="w0-r2-linear-factor-bank" and bank["literal_dimensions"]["affine"]==[4,19] and
         bank["output_coefficient_bits"][0]==290 and bank["affine"]=="3D-P1" and
         "theorem quadratic_w0_r2_affine_literal_eq :" in f[LP+"W0R2FactorBankChecked.lean"],
         "paid affine binding")
    body=h.between(f[dpath],"def quadraticW0R2AffineLiteral : QuadraticTimeTapes :=",
                   "def quadraticW0R2Guard29Literal")
    A=[]
    for row in h.vector(body,4):
        need(row.startswith("[") and row.endswith("]"),"affine list wrapper")
        cells=row[1:-1].split(",")
        need(len(cells)==19,"affine input width")
        A.append([h.intword(c,290) for c in cells])
    p0,p2=f[LP+"W0R0DenominatorPalette.lean"],f[LP+"W0R2TargetPalette.lean"]
    palette=[h.intword(c,116,False) for c in h.vector(h.between(p0,
        "def quadraticW0R0DenPalette : Fin 30→ℕ :=","def quadraticW0R0DenIndex"),30)]
    rank0=h.vector(h.between(p0,"def quadraticW0R0DenIndex : Fin 30→Fin 4→Fin 30 :=",
                                 "def quadraticW0R0DenExponent"),30)
    rank2=h.vector(h.between(p2,"def quadraticW0R2DenIndex : Fin 29→Fin 4→Fin 29 :=",
                                 "def quadraticW0R2DenExponent"),29)
    raw=h.vector(h.between(f[LP+"StrippedCentreData.lean"],
        "def quadraticStrippedCentreQ : Fin 3 → Fin 30 → Fin 4 → ℤ × ℕ :=",
        "end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace"),3)
    q0,q2=h.vector(raw[0],30),h.vector(raw[2],30)
    need(q2[0]=="![(0x0,0x1),(0x0,0x1),(0x0,0x1),(0x0,0x1)]","q2 leading structural zero")
    powers=[1]
    for _ in range(30):
        powers.append(h.prod(13,powers[-1]))
    need(palette==powers[1:],"denominator lattice")
    d=h.prod(4,powers[18])
    d13=h.prod(d,13)
    need(d==bank["D"] and d13.bit_length()<=80,"affine scale")
    def scale(c,ix,exponent):
        tok=re.fullmatch(r"\((-?0x[0-9a-f]+),(0x[0-9a-f]+)\)",c)
        need(tok is not None,"fraction grammar")
        n,den=h.intword(tok[1],392),h.intword(tok[2],116,False)
        e=h.idx(ix,exponent)+1
        need(den==powers[e]==palette[e-1],"denominator/stock rank mismatch")
        val=h.prod(n,powers[exponent-e])
        need(abs(val).bit_length()<=512 and h.prod(val,den)==h.prod(n,powers[exponent]),
             "selected coefficient or cross-multiplied exact comparison")
        return val
    Q0=[[] for _ in range(4)]
    Q2={j:[] for j in TAIL}
    for i in range(21):
        a,ar=h.vector(q0[i],4),h.vector(rank0[i],4)
        b,br=h.vector(q2[i+1],4),h.vector(rank2[i],4)
        for j in range(4):
            Q0[j].append(scale(a[j],ar[j],30))
        for j in TAIL:
            Q2[j].append(scale(b[j],br[j],29))
    return A,Q0,Q2,d13


def replay(h,A,Q0,Q2,d13):
    def sc(x): return h.bound(x,"scalar")
    def pc(x): return h.bound(x,"packed")
    raw={k:[0]*39 for k in POWERS}
    pairs=[(i,j) for i in range(4) for j in range(4) if i+j in raw]
    need(len(pairs)==14 and set(pairs)=={(i,j) for jx in TAIL
         for i,j,_ in PACKED_STENCIL[jx]} and 1 not in Q2 and 1 not in raw,"disjoint selector coverage")
    for i,j in pairs:
        k=i+j
        for s,a in enumerate(A[i]):
            for t,b in enumerate(Q0[j]):
                raw[k][s+t]=sc(raw[k][s+t]+h.prod(a,b))

    def folded(table, j, slot=None):
        total=0
        for k,w in FOLD[j]:
            value=table[k] if slot is None else table[k][slot]
            term=value if abs(w)==1 else h.prod(abs(w),value)
            total=sc(total+term if w>0 or slot is None else total-term)
        return total

    output={j:[] for j in TAIL}
    for j in TAIL:
        for i in range(39):
            direct=h.prod(d13,Q2[j][i]) if i<21 else 0
            output[j].append(sc(direct-folded(raw,j,i)))

    # Independent signed full-value replay: a fixed explicit stencil
    # from the quartic law, not the raw-degree coefficient grouping.
    a,b=[h.horner(row) for row in A],[h.horner(row) for row in Q0]
    packed={(i,j):h.prod(a[i],b[j],"packed") for i,j in pairs}
    for j in TAIL:
        value=h.prod(d13,h.horner(Q2[j]),"packed")
        for i,k,w in PACKED_STENCIL[j]:
            term=packed[i,k] if abs(w)==1 else h.prod(abs(w),packed[i,k],"packed")
            value=pc(value-term if w>0 else value+term)
        need(value==h.horner(output[j]),f"independent signed packed equality: limb {j}")

    def norm(row): return sc(sum(map(abs,row)))
    na,nq=[norm(row) for row in A],[norm(row) for row in Q0]
    norms={k:0 for k in POWERS}
    for i,j in pairs:
        norms[i+j]=sc(norms[i+j]+h.prod(na[i],nq[j]))
    cert,normbits={},{}
    for j in TAIL:
        low,high=output[j][:21],output[j][21:]
        sized=sc(h.prod(d13,norm(Q2[j]))+folded(norms,j))
        need(len(low)==21 and len(high)==18 and sc(sized+norm(low)+norm(high))<h.B,
             f"stock norm/radix carry gate: limb {j}")
        cert[j]=(low,high)
        normbits[j]=sized.bit_length()
    need(tuple(h.OBS[k] for k in ("scalar_products","packed_products","exact_divisions"))==
         (6299,364,0),"shared exact operation ledger")
    return cert,normbits


def build(cert):
    def listtext(xs): return "["+",".join(hex(x) for x in xs)+"]"
    ns="RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace"
    data="module\n\npublic import RKCert.ReviewedNative."+NS+"W0ClockJetRightTailRead\n"
    data+="public import RKCert.ReviewedNative."+NS+"W0ClockJetRightOneData\n\n@[expose] public section\n\n"
    data+="namespace "+ns+"\nopen IntegerPolyRootReplay (ZP)\n\n"
    for j in TAIL:
        leaf="quadraticW0ClockJetRight"+LABEL[j]
        lo,hi=cert[j]
        data+=f"def {leaf}Remainder : ZP := {listtext(lo)}\n"
        data+=f"def {leaf}Carry : ZP := {listtext(hi)}\n\n"
    data+="end "+ns+"\n"
    return {NS+"W0ClockJetRightTailData.lean":data.encode("utf-8"),
            **{p:s.encode("utf-8") for p,s in TEMPLATES.items()}}


def main():
    p=argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument("--selector",action="append",choices=(SELECTOR,),required=True)
    p.add_argument("--repo",type=Path,required=True)
    p.add_argument("--symbolic",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    need(a.selector==[SELECTOR] and a.repo.is_absolute() and a.repo.is_dir(),"fixed selector and rooted repo")
    need(a.symbolic.is_absolute() and a.out.is_absolute() and a.out.parent.is_dir() and
         not a.out.parent.is_symlink() and not os.path.lexists(a.out),"isolated absent output")
    lim=CAPS["memory_mib"]*(1<<20)
    resource.setrlimit(resource.RLIMIT_AS,(lim,lim))
    resource.setrlimit(resource.RLIMIT_CPU,(CAPS["wall_seconds"],CAPS["wall_seconds"]))
    need(len(PAID)==7,"wrong previous pin count")
    paid={name:pin(a.repo/name,digest) for name,digest in PAID.items()}
    support=pin(a.symbolic,SUPPORT_SHA)
    h=parser_from_pilot(a.repo,paid)
    raw={name:pin(a.repo/name,digest) for name,digest in h.PINS.items()}
    count=len(support)+sum(map(len,raw.values()))+sum(map(len,paid.values()))
    need(count<=CAPS["input_total_bytes"],"aggregate source byte cap")
    exact=shared_inputs(h,{k:v.decode("utf-8") for k,v in raw.items()})
    cert,normbits=replay(h,*exact)
    files=build(cert)
    order="".join(f"{sha(v)}  {PREFIX}{k}\n" for k,v in files.items()).encode("utf-8")
    receipt={"schema":"sdirk8-w0-clock-jet-right-tail-v1","selector":SELECTOR,
        "generator_sha256":sha(Path(__file__).read_bytes()),"support_sha256":SUPPORT_SHA,
        "paid_hashes":PAID,"input_pins":h.PINS,"total_input_bytes":count,
        "caps":CAPS,"observed":h.OBS,"limbs":list(TAIL),"width_split":[21,18],
        "shared_time_products":14,"raw_degrees":list(POWERS),"independent_fraction_checks":147,
        "stock_expression_norm_bits":normbits,"radix_bits":832,
        "lean_sha256":{name:sha(val) for name,val in files.items()},"order_sha256":sha(order),
        "scope":"Exactly the three unpaid right-factor limbs; no limb-one replay or decoding, no other factor."}
    files["ORDER.sha256"]=order
    files["receipt.json"]=(json.dumps(receipt,sort_keys=True,indent=2)+"\n").encode("utf-8")
    need(sum(map(len,files.values()))<=CAPS["output_total_bytes"],"bounded output size")
    a.out.mkdir()
    for k,v in files.items():
        (a.out/k).write_bytes(v)


if __name__=="__main__":
    main()
