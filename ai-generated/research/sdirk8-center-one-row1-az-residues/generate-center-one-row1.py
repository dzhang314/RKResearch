#!/usr/bin/env python3
"""Only three actual row-one words, BE bracket, and ordinary A/2Z."""
import ast
import functools
import hashlib
import json
import math
import re
import sys
from pathlib import Path

P, D, CAP, WIDTH = 1031, 33, 65, 6
MAX_EXP, MAX_BITS = 82, 5504
PF = "SDIRK8CleanOpeningArchiveVerticalCenter1"
SRC = Path("ai-generated/lean/RKCert/ReviewedNative")
LEAF = PF + "Row1AZResidues.lean"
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
ORDER = ("H", "E", "J", "BE", "A", "D")
CAPS = {"H":59, "E":58, "J":60, "BE":59, "A":36, "D":58}

LEAN = """module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1PaidOrdinaryRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixPilot

@[expose] public section

/-! One actual ordinary row at center one. Each integral carry has
its own small reflected check at the same original monic root. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open VerticalCenter1Record (monicComplement)
open VerticalCenter2Coefficients (checkedModBlocks read_mod_blocks prime_int_zero)
open VerticalCenter2Suffix (ordinaryA ordinaryZ)

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

private def h1Blocks : List ZP :=
  [monicComplement.take 6,(monicComplement.drop 6).take 6,(monicComplement.drop 12).take 6,
    (monicComplement.drop 18).take 6,(monicComplement.drop 24).take 6,(monicComplement.drop 30).take 6]

private theorem h1_blocks_exact : h1Blocks.flatten=monicComplement := by
  decide

private structure Row1Gate where
  radix : ℕ
  remBlocks : List ZP
  qBlocks : List ZP
  carryBlocks : List ZP

private def gateCheck (e : Expr) (C : Row1Gate) : Bool :=
  checkedModBlocks C.radix 1031 e h1Blocks C.remBlocks C.qBlocks C.carryBlocks

private theorem gateRead {R : Type*} [CommRing R] (f : PointField→+*R) (g : R)
    (root : eval monicComplement g=0) (e : Expr) (C : Row1Gate)
    (ok : gateCheck e C=true) :
    Packing.read g e=eval C.remBlocks.flatten g := by
  have hh : eval h1Blocks.flatten g=0 := by rw [h1_blocks_exact,root]
  exact read_mod_blocks g hh (prime_int_zero f) ok

@@DATA@@

private def hopShort : Expr := .atom hopGate.remBlocks.flatten
private def headShort : Expr := .atom headGate.remBlocks.flatten
private def shiftShort : Expr := .atom shiftGate.remBlocks.flatten
private def beamShort : Expr := .atom beamGate.remBlocks.flatten
private def row1P := centerOnePaidOrdinaryPairs 1
private def row1Q := centerOneOrdinaryQExpr row1P
private def row1Y := centerOneOrdinaryYExpr row1P
private def row1N := centerOnePaidNodalOfWords 1 hopShort headShort shiftShort
private def row1BEExpr := centerOneBEExpr row1Q row1Y row1N

private def row1AExpr : Expr :=
  centerOneForwardExpr row1P.x row1Q ⊠ beamShort

private def row1DTail : Expr :=
  .coeff 4 (row1Y ⊟ row1Q) ⊠ (row1Y ⊟ .coeff 2 row1Q) ⊠
    (row1Y ⊟ .coeff 3 row1Q) ⊠ row1N.main

private def row1DExpr : Expr :=
  row1Q ⊠ row1Y ⊠ beamShort ⊞ row1DTail

private theorem hop_check : gateCheck (centerOnePaidWordExpr centerOneTerminalHop 1) hopGate=true := by
  decide
private theorem head_check : gateCheck (centerOnePaidWordExpr centerOneTerminalHead 1) headGate=true := by
  decide
private theorem shift_check : gateCheck (centerOnePaidWordExpr centerOneTerminalShift 1) shiftGate=true := by
  decide
private theorem beam_check : gateCheck row1BEExpr beamGate=true := by
  decide
private theorem a_check : gateCheck row1AExpr aGate=true := by
  decide
private theorem d_check : gateCheck row1DExpr dGate=true := by
  decide

private theorem actual_row1_short_words {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    CenterOnePaidWordReads g 1 hopShort headShort shiftShort := by
  obtain ⟨h,e,j⟩:=actual_center_one_paid_word_reads f g root 1
  exact ⟨h.trans (gateRead f g root _ hopGate hop_check),e.trans (gateRead f g root _ headGate head_check),
    j.trans (gateRead f g root _ shiftGate shift_check)⟩

theorem actual_center_one_row1_ordinary_AZ_residues {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    let d:=-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2
    ordinaryA 1 g (1:R) (archiveCleanForwardNumerator (559:R)) p d 1=eval centerOneRow1AResidue g ∧
      2*ordinaryZ 1 g (1:R) p d 1=eval centerOneRow1DResidue g := by
  have words:=actual_row1_short_words f g root
  have az:=actual_center_one_paid_AZ_of_word_reads f g 1 hopShort headShort shiftShort words
  have beam : Packing.read g row1BEExpr=Packing.read g beamShort :=
    gateRead f g root row1BEExpr beamGate beam_check
  have ha : Packing.read g (centerOneOrdinaryAExpr row1P row1N)=Packing.read g row1AExpr := by
    change Packing.read g (centerOneForwardExpr row1P.x row1Q)*Packing.read g row1BEExpr=
      Packing.read g (centerOneForwardExpr row1P.x row1Q)*Packing.read g beamShort
    rw [beam]
  have hz : Packing.read g (centerOneOrdinaryDoubleZExpr row1P row1N)=Packing.read g row1DExpr := by
    change Packing.read g row1Q*Packing.read g row1Y*Packing.read g row1BEExpr+Packing.read g row1DTail=
      Packing.read g row1Q*Packing.read g row1Y*Packing.read g beamShort+Packing.read g row1DTail
    rw [beam]
  exact ⟨az.1.trans (ha.trans (gateRead f g root row1AExpr aGate a_check)),
    az.2.trans (hz.trans (gateRead f g root row1DExpr dGate d_check))⟩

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


def certificate(name,e,h):
    cap=CAPS[name]
    need(slots(e)<=cap,"named raw degree cap exceeded: "+name)
    r,q=reduce_mod(prime_coeffs(e),h)
    need(1<=len(r)<=D and len(q)<=cap-D,"remainder or quotient cap exceeded")
    for x in range(cap):
        rhs=(scalar(atom(r),x,True)+scalar(atom(h),x,True)*scalar(atom(q),x,True))%P
        need(rhs==scalar(e,x,True),"independent row1 scalar comparison failed: "+name)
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


def mass(j):
    need(1<=j<=8,"mass index outside terminal scope")
    n,r=divmod(40320,math.factorial(j))
    need(r==0,"mass not integral")
    return n


def derive_row1(raw,suffix,h):
    r0,r1,r2=map(atom,raw)
    s0,s1,s2=map(atom,suffix)
    x,one=atom([0,1]),atom([1])
    ga=(559**3*558**2*557)%P
    p0x,p0z=sc(560,x),one
    p1x,p1z=sc(1119,x),one
    p2x,p2z=mul(x,sub(sc(ga,r1),sc(556,r0))),r0
    d=mul(x,r2)

    def word(t):
        def u(j):
            return add(sub(sc((j+1)*(j+2),mul(s0,t[j+2])),sc(j+1,mul(s1,t[j+1]))),mul(s2,t[j]))

        return add(sub(sc(2,mul(p0z,p2z,u(2))),mul(add(mul(p0z,p2x),mul(p0x,p2z)),u(1))),
                   mul(p0x,p2x,u(0)))

    exprs = {
        "H":word([atom([0,2*mass(j+3),-2*mass(j+2)]) for j in range(5)]),
        "E":word([atom([0,2*mass(j+2)]) for j in range(5)]),
        "J":word([atom([-2*mass(j+4),0,0,2*mass(j+1)]) for j in range(5)]),
    }
    proof={name:certificate(name,exprs[name],h) for name in ("H","E","J")}
    H,E,J=(atom(proof[n]["residue"]) for n in ("H","E","J"))
    q,y=mul(x,p1z),sub(p1z,p1x)
    nm,ne,no=mul(r0,H),sub(mul(sc(-1,r0),J),mul(d,E)),mul(sc(-1,p1z),d,H)
    be=add(mul(add(sc(-44,q),sc(24,y)),nm),sc(24,no),mul(sub(sc(24,q),sc(12,y)),ne))
    proof["BE"]=certificate("BE",be,h)
    kept_be=atom(proof["BE"]["residue"])
    F=sub(add(sc(-3360,mul(q,q,q)),sc(30,mul(p1x,q,q)),sc(8343,mul(p1x,p1x,q))),
          sc(2226,mul(p1x,p1x,p1x)))
    d_tail=mul(sc(4,sub(y,q)),sub(y,sc(2,q)),sub(y,sc(3,q)),nm)
    proof["A"]=certificate("A",mul(F,kept_be),h)
    proof["D"]=certificate("D",add(mul(q,y,kept_be),d_tail),h)
    need(tuple(proof)==ORDER,"not exactly six ordered gate receipts")
    return proof


def emit_data(proof):
    specs=(("H","hopGate",None),("E","headGate",None),("J","shiftGate",None),
           ("BE","beamGate",None),("A","aGate","A"),("D","dGate","D"))
    out=[]
    for key,name,export in specs:
        c=proof[key]
        rem=str(blocks(c["residue"]))
        if export:
            out += [f"def centerOneRow1{export}ResidueBlocks : List ZP := {rem}",
                    f"def centerOneRow1{export}Residue : ZP := centerOneRow1{export}ResidueBlocks.flatten"]
            rem=f"centerOneRow1{export}ResidueBlocks"
        out.append(f"private def {name} : Row1Gate :=")
        out.append(f"  ⟨{c['radix']},{rem},{blocks(c['quotient'])},{blocks(c['carry'])}⟩")
        out.append("")
    return "\n".join(out)


def main():
    need(len(sys.argv)==4,"usage: generate-center-one-row1.py ROOT PINNED_AUDIT_RECEIPT ABSENT_OUTPUT")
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
    need(sha(json_bytes(audit["scaled_candidate"]))==CANDIDATE_SHA,"scaled target candidate digest mismatch")
    need(len(audit["source_pins"])==21 and audit["source_pins"][PF+"PaidOrdinaryRead.lean"]==PAID_READER,
         "audit ingress mismatch")
    pins={**audit["source_pins"],**EXTRA}
    need(len(pins)==24,"unexpected input pin count")
    text={}
    for n,hash_ in pins.items():
        raw=(root/SRC/n).read_bytes()
        need(sha(raw)==hash_,"source pin mismatch "+n)
        text[n]=raw.decode("utf-8")

    raw=[literal(text[PF+f"RawR{i}Residue.lean"],f"centerOneR{i}Residue","ZP",(n,))
         for i,n in enumerate((23,23,25))]
    suff=[literal(text[PF+n+".lean"],f"centerOneSuffixS{i}ResidueBlocks","List ZP",range(1,D+1))
          for i,n in enumerate(("ZProdSuffix","CrossSuffix","XProdSuffix"))]
    taps=text[PF+"OpeningWordRead.lean"]
    need("def centerOneFirstOpeningTap (i : Fin 3) : Fin 3 := ![1,0,0] i" in taps and
         "def centerOneSecondOpeningTap (i : Fin 3) : Fin 3 := ![2,2,1] i" in taps,
         "stock row1 opening selectors are not (0,2)")
    h=literal(text[PF+"H1Factor.lean"],"monicComplement","ZP",(34,))
    need(h[-1]==1,"original modulus is not monic")
    proof=derive_row1(raw,suff,h)

    lean=LEAN.replace("@@DATA@@",emit_data(proof)).encode("utf-8")
    order=f"{sha(lean)}  {LEAF}\n".encode("utf-8")
    rec={"target":"one actual center-one ordinary row1: H,E,J,BE,A,and 2Z",
         "ordinary_row_index":1,"opening_selector_pair":[0,2],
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
