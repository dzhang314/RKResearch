#!/usr/bin/env python3
"""Only the final seven gates linking the selected actual scaled minor."""
import ast
import functools
import hashlib
import json
import re
import sys
from pathlib import Path

P, D, CAP, WIDTH = 1031, 33, 65, 6
MAX_EXP, MAX_BITS = 82, 5504
PF = "SDIRK8CleanOpeningArchiveVerticalCenter1"
SRC = Path("ai-generated/lean/RKCert/ReviewedNative")
LEAF = PF + "FinalScaledMinor.lean"
AUDIT_SHA = "6352f02a86bc489c0f4999e826d41b4dee4fa3932347254b537f244e6d445101"
CANDIDATE_SHA = "8258a3698ce6746ebc156f2dc2acc1e357441170be2dd6dc2cfadc5d38bfe483"
AUDIT_GENERATOR_SHA = "31ffb2210641475c867b1fc377bcf8f1cf34b8cf7cac522d10eade64b368fc3e"
PAID_READER = "a22e35901dbbdcb1f9f84d47ae6fecb400dce5f25769dbc45b513c4bb2a3d5bd"
EXTRA = {
    "SDIRK8CleanOpeningArchiveVerticalCenter2SuffixPilot.lean":
        "acc1adde9af08c7a39d22b8b6fe58b738c46940bc09487ae8c13e1e0c0dbc8fb",
    "IntegerChunkedBezout.lean": "8eba42b642704d515f6b86ce680dc8be232e40482f97e7e6e63bc62f27293b8f",
    "IntegerPackedExprEquality.lean": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
}
ROWS = {
    PF + "Row0AZResidues.lean": "c43991de9c295cfb662cf99590726213dd7dc8dcd461e6791e48bd593221d22f",
    PF + "Row1AZResidues.lean": "56dd80297482e9efaa7cfc91e686fbf5fcecdc145ade7608a17009f4cb3a16a0",
    PF + "Row2AZResidues.lean": "8f22304b7cc8d41583c957753b2e280617f87eabd72ce68496e4a3b9c483c54f",
}
ORDER = ("P0", "P1", "P2", "T0", "T1", "T2", "Final")
CAPS = {name:(57 if name=="Final" else 65) for name in ORDER}

LEAN = """module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1PaidMinorAssembly
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Row0AZResidues
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Row1AZResidues
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1Row2AZResidues
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixPilot
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Link the selected actual omitted-row-three minor to the checked
scaled candidate. The read is precisely four times the actual
minor. Six actual row reads and seven local carries retain every
sign, wedge, and factor, at the original monic root. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open VerticalCenter1Record (monicComplement)
open VerticalCenter2Coefficients (checkedModBlocks read_mod_blocks prime_int_zero)

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

private def h1Blocks : List ZP :=
  [monicComplement.take 6,(monicComplement.drop 6).take 6,(monicComplement.drop 12).take 6,
    (monicComplement.drop 18).take 6,(monicComplement.drop 24).take 6,(monicComplement.drop 30).take 6]

private theorem h1_blocks_exact : h1Blocks.flatten=monicComplement := by
  decide

private structure FinalMinorGate where
  radix : ℕ
  remBlocks : List ZP
  qBlocks : List ZP
  carryBlocks : List ZP

private def gateCheck (e : Expr) (C : FinalMinorGate) : Bool :=
  checkedModBlocks C.radix 1031 e h1Blocks C.remBlocks C.qBlocks C.carryBlocks

private theorem gateRead {R : Type*} [CommRing R] (f : PointField→+*R) (g : R)
    (root : eval monicComplement g=0) (e : Expr) (C : FinalMinorGate)
    (ok : gateCheck e C=true) :
    Packing.read g e=eval C.remBlocks.flatten g := by
  have hh : eval h1Blocks.flatten g=0 := by rw [h1_blocks_exact,root]
  exact read_mod_blocks g hh (prime_int_zero f) ok

@@DATA@@

private def rowA : Fin 3→Expr :=
  ![.atom centerOneRow0AResidue,.atom centerOneRow1AResidue,.atom centerOneRow2AResidue]

private def rowD : Fin 3→Expr :=
  ![.atom centerOneRow0DResidue,.atom centerOneRow1DResidue,.atom centerOneRow2DResidue]

private def pairExpr : Fin 3→Expr :=
  ![rowD 1 ⊠ rowD 2,rowD 0 ⊠ rowD 2,rowD 0 ⊠ rowD 1]

private def pairShort : Fin 3→Expr :=
  ![.atom p0Gate.remBlocks.flatten,.atom p1Gate.remBlocks.flatten,.atom p2Gate.remBlocks.flatten]

private def termExpr (i : Fin 3) : Expr := rowA i ⊠ pairShort i

private def termShort : Fin 3→Expr :=
  ![.atom t0Gate.remBlocks.flatten,.atom t1Gate.remBlocks.flatten,.atom t2Gate.remBlocks.flatten]

private theorem pair0_check : gateCheck (pairExpr 0) p0Gate=true := by decide
private theorem pair1_check : gateCheck (pairExpr 1) p1Gate=true := by decide
private theorem pair2_check : gateCheck (pairExpr 2) p2Gate=true := by decide
private theorem term0_check : gateCheck (termExpr 0) t0Gate=true := by decide
private theorem term1_check : gateCheck (termExpr 1) t1Gate=true := by decide
private theorem term2_check : gateCheck (termExpr 2) t2Gate=true := by decide

private theorem final_check :
    gateCheck (centerOnePaidMinorAssembly termShort) finalGate=true := by
  decide

variable {R : Type*} [CommRing R]

private theorem fit_a (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    CenterOneOmittedAFits g rowA := by
  intro i
  fin_cases i
  · exact (actual_center_one_row0_ordinary_AZ_residues f g root).1
  · exact (actual_center_one_row1_ordinary_AZ_residues f g root).1
  · exact (actual_center_one_row2_ordinary_AZ_residues f g root).1

private theorem fit_d (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    CenterOneOmittedDoubleZFits g rowD := by
  intro i
  fin_cases i
  · exact (actual_center_one_row0_ordinary_AZ_residues f g root).2
  · exact (actual_center_one_row1_ordinary_AZ_residues f g root).2
  · exact (actual_center_one_row2_ordinary_AZ_residues f g root).2

private theorem pair_join (g : R) (a b c bc t : Expr)
    (hp : Packing.read g (b ⊠ c)=Packing.read g bc)
    (ht : Packing.read g (a ⊠ bc)=Packing.read g t) :
    Packing.read g a*Packing.read g b*Packing.read g c=Packing.read g t := by
  change Packing.read g b*Packing.read g c=Packing.read g bc at hp
  change Packing.read g a*Packing.read g bc=Packing.read g t at ht
  rw [mul_assoc,hp,ht]

/-- The selected actual minor has the recorded scaled read, without
cancelling 4 or asserting any invertibility of the candidate. -/
theorem actual_center_one_scaled_omitted_three_residue
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    4*archiveCenterMinor (1:Fin 3) g (559:R) (1:R) ((3:Fin 4).succAbove)=
      eval centerOneScaledOmittedMinorCandidate g := by
  have t0 : Packing.read g (rowA 0)*Packing.read g (rowD 1)*Packing.read g (rowD 2)=
      Packing.read g (termShort 0) :=
    pair_join g (rowA 0) (rowD 1) (rowD 2) (pairShort 0) (termShort 0)
      (gateRead f g root (pairExpr 0) p0Gate pair0_check)
      (gateRead f g root (termExpr 0) t0Gate term0_check)
  have t1 : Packing.read g (rowA 1)*Packing.read g (rowD 0)*Packing.read g (rowD 2)=
      Packing.read g (termShort 1) :=
    pair_join g (rowA 1) (rowD 0) (rowD 2) (pairShort 1) (termShort 1)
      (gateRead f g root (pairExpr 1) p1Gate pair1_check)
      (gateRead f g root (termExpr 1) t1Gate term1_check)
  have t2 : Packing.read g (rowA 2)*Packing.read g (rowD 0)*Packing.read g (rowD 1)=
      Packing.read g (termShort 2) :=
    pair_join g (rowA 2) (rowD 0) (rowD 1) (pairShort 2) (termShort 2)
      (gateRead f g root (pairExpr 2) p2Gate pair2_check)
      (gateRead f g root (termExpr 2) t2Gate term2_check)
  exact (actual_center_one_paid_minor_assembly f g rowA rowD termShort
    (fit_a f g root) (fit_d f g root) t0 t1 t2).trans
      (gateRead f g root (centerOnePaidMinorAssembly termShort) finalGate final_check)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
"""


def need(ok, why):
    if not ok:
        raise ValueError(why)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def json_bytes(obj):
    return (json.dumps(obj, indent=2, sort_keys=True) + "\n").encode("utf-8")


def literal(text, name, typ, slots):
    m = re.findall(rf"^def {name} : {typ} :=\s*(\[[^\n]*\])$", text, re.M)
    need(len(m) == 1, "cannot isolate " + name)
    arr = ast.literal_eval(m[0])
    need(type(arr) is list, "not a literal list " + name)
    if typ == "List ZP":
        need(1 <= len(arr) <= 6 and all(type(a) is list and 1 <= len(a) <= 6 for a in arr),
             "wrong literal blocks " + name)
        arr = [x for a in arr for x in a]
    need(len(arr) in slots and all(type(a) is int and 0 <= a < P for a in arr), "bad coefficients " + name)
    return arr


def atom(v):
    return ("a", tuple(v))


def add(*nodes):
    r = nodes[0]
    for n in nodes[1:]:
        r = ("+",r,n)
    return r


def sub(a,b):
    return ("-",a,b)


def mul(*nodes):
    r = nodes[0]
    for n in nodes[1:]:
        r = ("*",r,n)
    return r


def sc(k,a):
    return ("c",k,a)


@functools.lru_cache(None)
def slots(e):
    op = e[0]
    if op == "a":
        return max(len(e[1]),1)
    if op == "c":
        return slots(e[2])
    if op == "*":
        return slots(e[1])+slots(e[2])-1
    return max(slots(e[1]),slots(e[2]))


@functools.lru_cache(None)
def weight(e):
    op = e[0]
    if op == "a":
        return sum(map(abs,e[1]))
    if op == "c":
        return abs(e[1])*weight(e[2])
    if op == "*":
        return weight(e[1])*weight(e[2])
    return weight(e[1])+weight(e[2])


@functools.lru_cache(None)
def prime_coeffs(e):
    op = e[0]
    n = slots(e)
    need(n <= CAP, "tree node exceeds 65 slots")
    if op == "a":
        return tuple(x%P for x in e[1]) or (0,)
    if op == "c":
        return tuple(e[1]*x%P for x in prime_coeffs(e[2]))
    a,b = prime_coeffs(e[1]),prime_coeffs(e[2])
    if op == "*":
        out = [0]*n
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j]=(out[i+j]+x*y)%P
        return tuple(out)
    sign = 1 if op == "+" else -1
    return tuple(((a[i] if i<len(a) else 0)+sign*(b[i] if i<len(b) else 0))%P for i in range(n))


def norm(v):
    return sum(map(abs,v))


def horner(v,x,lim):
    h=0
    for a in reversed(v):
        h=lim(h*x+a)
    return h


@functools.lru_cache(None)
def scalar(e,x,cyclic):
    def lim(n):
        if cyclic:
            return n%P
        need(abs(n).bit_length()<=MAX_BITS,"packed operand exceeds bit cap")
        return n

    op=e[0]
    if op=="a":
        return horner(e[1],x,lim)
    if op=="c":
        return lim(e[1]*scalar(e[2],x,cyclic))
    a,b=scalar(e[1],x,cyclic),scalar(e[2],x,cyclic)
    return lim(a*b if op=="*" else a+b if op=="+" else a-b)


def trim(v):
    while len(v)>1 and v[-1]==0:
        v.pop()
    return v


def reduce_mod(raw,h):
    w=list(raw)
    q=[0]*max(len(w)-D,0)
    for i in range(len(w)-1,D-1,-1):
        j=i-D
        q[j]=w[i]
        for k,x in enumerate(h):
            w[j+k]=(w[j+k]-q[j]*x)%P
    need(not any(w[D:]),"nonzero high term after monic division")
    return trim(w[:D]),trim(q)


def signed_digits(n,radix,cap):
    out=[]
    while n and len(out)<cap:
        n,a=divmod(n,radix)
        need(a!=radix//2,"balanced digit ambiguous")
        if a>radix//2:
            n+=1
            a-=radix
        out.append(a)
    need(n==0,"signed carry exceeds gate cap")
    return out


def blocks(v):
    return [v[i:i+WIDTH] for i in range(0,len(v),WIDTH)]


def certificate(name,e,h,expected=None):
    cap=CAPS[name]
    need(slots(e)<=cap,"named raw degree cap exceeded: "+name)
    r,q=reduce_mod(prime_coeffs(e),h)
    need(1<=len(r)<=D and len(q)<=cap-D,"remainder or quotient cap exceeded")
    if expected is not None:
        need(r+[0]*(D-len(r))==expected,"final residue differs from exact scaled candidate")
        r=list(expected)
    for x in range(cap):
        rhs=(scalar(atom(r),x,True)+scalar(atom(h),x,True)*scalar(atom(q),x,True))%P
        need(rhs==scalar(e,x,True),"independent row0 scalar comparison failed: "+name)
    upper=2*(weight(e)+norm(r)+norm(h)*norm(q))
    exp=max(2,upper.bit_length())
    need(exp<=MAX_EXP,"radix exponent exceeds bound")
    radix=1<<exp
    lhs=scalar(e,radix,False)
    pr=scalar(atom(r),radix,False)
    phq=scalar(mul(atom(h),atom(q)),radix,False)
    def lim(v):
        need(abs(v).bit_length()<=MAX_BITS,"packed replay exceeds bit cap")
        return v

    z,extra=divmod(lim(lim(lhs-pr)-phq),P)
    need(extra==0 and abs(z).bit_length()<=MAX_BITS,"invalid packed difference")
    k=signed_digits(z,radix,cap)
    need(lhs==lim(lim(pr+phq)+lim(P*scalar(atom(k),radix,False))),"exact packed replay mismatch")
    reflected=weight(e)+norm(r)+norm(h)*norm(q)+P*norm(k)
    need(reflected<radix,"strict reflected weight check failed")
    return {"cap":cap,"actual_raw":slots(e),"tested_points":cap,"radix":radix,"radix_exponent":exp,
            "residue":r,"quotient":q,"carry":k,"strict_total_weight":reflected,
            "integer_bits":[abs(a).bit_length() for a in (lhs,pr,phq,z)]}


def derive_final(A,B,raw,h,candidate):
    r0,r1=map(atom,raw)
    x,one=atom([0,1]),atom([1])
    ga=(559**3*558**2*557)%P
    paired=[(sc(560,x),one),(sc(1119,x),one),(mul(x,sub(sc(ga,r1),sc(556,r0))),r0)]
    av,dv=list(map(atom,A)),list(map(atom,B))
    terms=((1,2),(0,2),(0,1))
    proof={}
    pp=[]
    for i,(j,k) in enumerate(terms):
        key=f"P{i}"
        proof[key]=certificate(key,mul(dv[j],dv[k]),h)
        pp.append(atom(proof[key]["residue"]))
    tt=[]
    for i in range(3):
        key=f"T{i}"
        proof[key]=certificate(key,mul(av[i],pp[i]),h)
        tt.append(atom(proof[key]["residue"]))

    def wedge(i,j):
        a,b=paired[i],paired[j]
        return sub(mul(a[0],b[1]),mul(a[1],b[0]))

    signed=add(sub(mul(tt[0],wedge(1,2)),mul(tt[1],wedge(0,2))),mul(tt[2],wedge(0,1)))
    proof["Final"]=certificate("Final",sc(2238**2,mul(x,signed)),h,candidate)
    need(tuple(proof)==ORDER,"not exactly seven ordered final certificates")
    return proof


def emit_data(proof):
    names=("p0Gate","p1Gate","p2Gate","t0Gate","t1Gate","t2Gate","finalGate")
    out=[]
    for key,name in zip(ORDER,names):
        c=proof[key]
        rem=str(blocks(c["residue"]))
        if key=="Final":
            out += [f"def centerOneScaledOmittedMinorCandidateBlocks : List ZP := {rem}",
                    "def centerOneScaledOmittedMinorCandidate : ZP :=",
                    "  centerOneScaledOmittedMinorCandidateBlocks.flatten"]
            rem="centerOneScaledOmittedMinorCandidateBlocks"
        out += [f"private def {name} : FinalMinorGate :=",
                f"  ⟨{c['radix']},{rem},{blocks(c['quotient'])},{blocks(c['carry'])}⟩",""]
    return "\n".join(out)


def main():
    need(len(sys.argv)==4,"usage: generate-center-one-final-scaled.py ROOT PINNED_AUDIT_RECEIPT ABSENT_OUTPUT")
    root=Path(sys.argv[1]).resolve(strict=True)
    audit_path=Path(sys.argv[2]).resolve(strict=True)
    outarg=Path(sys.argv[3])
    need(outarg.is_absolute() and outarg.name not in ("",".",".."),"output must be absolute")
    out=outarg.parent.resolve(strict=True)/outarg.name
    need(root!=out and root not in out.parents,"output inside canonical checkout")
    need(not out.exists() and not out.is_symlink(),"output must be absent")
    audit_bytes=audit_path.read_bytes()
    need(sha(audit_bytes)==AUDIT_SHA,"independent pure candidate receipt pin mismatch")
    audit=json.loads(audit_bytes)
    target=audit["scaled_candidate"]
    need(type(target) is list and len(target)==33 and all(type(a) is int and 0<=a<P for a in target),
         "candidate outside 33-slot residue shape")
    need(sha(json_bytes(target))==CANDIDATE_SHA,"scaled candidate digest mismatch")
    need(len(audit["source_pins"])==21 and audit["source_pins"][PF+"PaidOrdinaryRead.lean"]==PAID_READER,
         "audit ingress mismatch")
    pins={**audit["source_pins"],**EXTRA,**ROWS}
    need(len(pins)==27,"unexpected source pin count")
    text={}
    for n,hash_ in pins.items():
        b=(root/SRC/n).read_bytes()
        need(sha(b)==hash_,"input pin mismatch "+n)
        text[n]=b.decode("utf-8")
    assembly=text[PF+"PaidMinorAssembly.lean"]
    need("4*archiveCenterMinor (1:Fin 3) g (559:R) (1:R) ((3:Fin 4).succAbove)" in assembly and
         ".coeff ((2238:ℤ)^2)" in assembly,"scaled theorem or prefactor changed")

    def paid_rows(symbol):
        return [literal(text[PF+f"Row{i}AZResidues.lean"],f"centerOneRow{i}{symbol}ResidueBlocks",
                        "List ZP",range(1,D+1)) for i in range(3)]

    raw=[literal(text[PF+f"RawR{i}Residue.lean"],f"centerOneR{i}Residue","ZP",(23,)) for i in (0,1)]
    h=literal(text[PF+"H1Factor.lean"],"monicComplement","ZP",(34,))
    need(h[-1]==1,"original modulus is not monic")
    proof=derive_final(paid_rows("A"),paid_rows("D"),raw,h,target)

    lean=LEAN.replace("@@DATA@@",emit_data(proof)).encode("utf-8")
    order=f"{sha(lean)}  {LEAF}\n".encode("utf-8")
    rec={"target":"4 times actual center-one omitted-row-three minor, same scaled candidate",
         "input_audit_generator_sha256":AUDIT_GENERATOR_SHA,"input_audit_receipt_sha256":AUDIT_SHA,
         "input_scaled_candidate_sha256":CANDIDATE_SHA,"source_pins":pins,"max_slots":CAP,
         "max_bits":MAX_BITS,"max_radix_exponent":MAX_EXP,"chunk_width":WIDTH,"gates":proof,
         "lean_file":LEAF,"lean_sha256":sha(lean),"order_sha256":sha(order)}
    payload=json_bytes(rec)
    out.mkdir(exist_ok=False)
    (out/LEAF).write_bytes(lean)
    (out/"LEAN-ORDER.sha256").write_bytes(order)
    (out/"receipt.json").write_bytes(payload)
    print(json.dumps({"lean_sha256":sha(lean),"order_sha256":sha(order),"receipt_sha256":sha(payload),
                      "slots":{n:[a["actual_raw"],len(a["residue"]),len(a["quotient"]),len(a["carry"])]
                               for n,a in proof.items()}},sort_keys=True))


if __name__=="__main__":
    main()
