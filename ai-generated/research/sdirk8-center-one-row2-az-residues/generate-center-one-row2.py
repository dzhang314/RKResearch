#!/usr/bin/env python3
"""Only actual row-two M/T and bounded ordinary A/2Z gates."""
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
LEAF = PF + "Row2AZResidues.lean"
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
ORDER = ("M", "T", "BE", "QS", "NS", "F", "A", "QY", "P12", "P123", "D")
CAPS = {"M":59, "T":61, "BE":58, "QS":47, "NS":47, "F":56,
        "A":65, "QY":47, "P12":47, "P123":56, "D":65}

LEAN = """module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1PaidOrdinaryRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixPilot
import Mathlib.Tactic.Ring

@[expose] public section

/-! The third actual ordinary row at center one. The exact M/T
combinations avoid three independent intermediate word carries.
Every certificate uses the same original monic root. -/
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

private structure Row2Gate where
  radix : ℕ
  remBlocks : List ZP
  qBlocks : List ZP
  carryBlocks : List ZP

private def gateCheck (e : Expr) (C : Row2Gate) : Bool :=
  checkedModBlocks C.radix 1031 e h1Blocks C.remBlocks C.qBlocks C.carryBlocks

private theorem gateRead {R : Type*} [CommRing R] (f : PointField→+*R) (g : R)
    (root : eval monicComplement g=0) (e : Expr) (C : Row2Gate)
    (ok : gateCheck e C=true) :
    Packing.read g e=eval C.remBlocks.flatten g := by
  have hh : eval h1Blocks.flatten g=0 := by rw [h1_blocks_exact,root]
  exact read_mod_blocks g hh (prime_int_zero f) ok

@@DATA@@

private def row2P := centerOnePaidOrdinaryPairs (2:Fin 3)
private def row2R0 := centerOnePaidRawExpr (0:Fin 3)
private def row2K := centerOneOrdinaryDefectExpr centerOnePaidRawExpr
private def row2Q := centerOneOrdinaryQExpr row2P
private def row2Y := centerOneOrdinaryYExpr row2P
private def row2H := centerOnePaidWordExpr centerOneTerminalHop (2:Fin 3)
private def row2E := centerOnePaidWordExpr centerOneTerminalHead (2:Fin 3)
private def row2J := centerOnePaidWordExpr centerOneTerminalShift (2:Fin 3)
private def row2N := centerOnePaidNodalOfWords (2:Fin 3) row2H row2E row2J
private def row2MExpr := row2R0 ⊠ row2H
private def row2TExpr := row2R0 ⊠ row2J ⊞ row2K ⊠ row2E

private def mShort : Expr := .atom mGate.remBlocks.flatten
private def tShort : Expr := .atom tGate.remBlocks.flatten
private def beamShort : Expr := .atom beamGate.remBlocks.flatten
private def qSqShort : Expr := .atom qSqGate.remBlocks.flatten
private def nSqShort : Expr := .atom nSqGate.remBlocks.flatten
private def forwardShort : Expr := .atom forwardGate.remBlocks.flatten
private def qyShort : Expr := .atom qyGate.remBlocks.flatten
private def pairShort : Expr := .atom pairGate.remBlocks.flatten
private def tripleShort : Expr := .atom tripleGate.remBlocks.flatten

private def row2BEExpr : Expr :=
  ((.coeff (-44) row2Q ⊞ .coeff 24 row2Y) ⊟ .coeff 24 row2K) ⊠ mShort ⊟
    (.coeff 24 row2Q ⊟ .coeff 12 row2Y) ⊠ tShort

private def row2QSq := row2Q ⊠ row2Q
private def row2NSq := row2P.x ⊠ row2P.x

private def row2FExpr : Expr :=
  qSqShort ⊠ (.coeff (-3360) row2Q ⊞ .coeff 30 row2P.x) ⊞
    nSqShort ⊠ (.coeff 8343 row2Q ⊟ .coeff 2226 row2P.x)

private def row2AExpr := forwardShort ⊠ beamShort

private def row2L1 := row2Y ⊟ row2Q
private def row2L2 := row2Y ⊟ .coeff 2 row2Q
private def row2L3 := row2Y ⊟ .coeff 3 row2Q
private def row2QY := row2Q ⊠ row2Y
private def row2Pair := row2L1 ⊠ row2L2
private def row2Triple := pairShort ⊠ row2L3
private def row2DExpr := qyShort ⊠ beamShort ⊞ (.coeff 4 tripleShort) ⊠ mShort

private theorem m_check : gateCheck row2MExpr mGate=true := by decide
private theorem t_check : gateCheck row2TExpr tGate=true := by decide
private theorem beam_check : gateCheck row2BEExpr beamGate=true := by decide
private theorem qsq_check : gateCheck row2QSq qSqGate=true := by decide
private theorem nsq_check : gateCheck row2NSq nSqGate=true := by decide
private theorem forward_check : gateCheck row2FExpr forwardGate=true := by decide
private theorem a_check : gateCheck row2AExpr aGate=true := by decide
private theorem qy_check : gateCheck row2QY qyGate=true := by decide
private theorem pair_check : gateCheck row2Pair pairGate=true := by decide
private theorem triple_check : gateCheck row2Triple tripleGate=true := by decide
private theorem d_check : gateCheck row2DExpr dGate=true := by decide

variable {R : Type*} [CommRing R]

/-- The third ordinary pair has z=r literally. This law does not
divide by r, d, the head, or any of the clock factors. -/
private theorem be_scalar (r d H E J q y M T : R) (hm : r*H=M) (ht : r*J+d*E=T) :
    (-44*q+24*y)*(r*H)+24*((-r)*d*H)+(24*q-12*y)*((-r)*J-d*E)=
      ((-44*q+24*y)-24*d)*M-(24*q-12*y)*T := by
  rw [←hm,←ht]
  ring

private theorem cubic_scalar (a b c d n q Q2 N2 : R) (hq : q*q=Q2) (hn : n*n=N2) :
    a*(q*q*q)+b*(n*q*q)+c*(n*n*q)-d*(n*n*n)=Q2*(a*q+b*n)+N2*(c*q-d*n) := by
  rw [←hq,←hn]
  ring

private theorem ze_scalar (c q y b B l1 l2 l3 m M U P12 P123 : R)
    (hb : b=B) (hm : m=M) (hU : q*y=U) (hp : l1*l2=P12) (ht : P12*l3=P123) :
    q*y*b+c*l1*l2*l3*m=U*B+c*P123*M := by
  rw [←hb,←hm,←hU,←ht,←hp]
  ring

private theorem row2_be_split (g : R)
    (hm : Packing.read g row2MExpr=Packing.read g mShort)
    (ht : Packing.read g row2TExpr=Packing.read g tShort) :
    Packing.read g (centerOneBEExpr row2Q row2Y row2N)=Packing.read g row2BEExpr := by
  change Packing.read g
    ((.coeff (-44) row2Q ⊞ .coeff 24 row2Y) ⊠ row2MExpr ⊞
      .coeff 24 ((.coeff (-1) row2R0) ⊠ row2K ⊠ row2H) ⊞
      (.coeff 24 row2Q ⊟ .coeff 12 row2Y) ⊠
        ((.coeff (-1) row2R0) ⊠ row2J ⊟ row2K ⊠ row2E))=_
  simp only [row2BEExpr,row2MExpr,Packing.read,Int.cast_neg,Int.cast_ofNat,Int.cast_one,neg_one_mul]
  exact be_scalar (Packing.read g row2R0) (Packing.read g row2K)
    (Packing.read g row2H) (Packing.read g row2E) (Packing.read g row2J)
    (Packing.read g row2Q) (Packing.read g row2Y) (Packing.read g mShort) (Packing.read g tShort)
    hm ht

private theorem row2_forward_split (g : R)
    (hq : Packing.read g row2QSq=Packing.read g qSqShort)
    (hn : Packing.read g row2NSq=Packing.read g nSqShort) :
    Packing.read g (centerOneForwardExpr row2P.x row2Q)=Packing.read g row2FExpr := by
  let n:=Packing.read g row2P.x
  let q:=Packing.read g row2Q
  change ((-3360:ℤ):R)*(q*q*q)+((30:ℤ):R)*(n*q*q)+((8343:ℤ):R)*(n*n*q)-((2226:ℤ):R)*(n*n*n)=
    Packing.read g qSqShort*(((-3360:ℤ):R)*q+((30:ℤ):R)*n)+
      Packing.read g nSqShort*(((8343:ℤ):R)*q-((2226:ℤ):R)*n)
  exact cubic_scalar _ _ _ _ n q _ _ hq hn

private theorem row2_double_z_split (g : R)
    (hb : Packing.read g (centerOneBEExpr row2Q row2Y row2N)=Packing.read g beamShort)
    (hm : Packing.read g row2MExpr=Packing.read g mShort)
    (hy : Packing.read g row2QY=Packing.read g qyShort)
    (hp : Packing.read g row2Pair=Packing.read g pairShort)
    (ht : Packing.read g row2Triple=Packing.read g tripleShort) :
    Packing.read g (centerOneOrdinaryDoubleZExpr row2P row2N)=Packing.read g row2DExpr := by
  change Packing.read g row2Q*Packing.read g row2Y*Packing.read g (centerOneBEExpr row2Q row2Y row2N)+
      ((4:ℤ):R)*Packing.read g row2L1*Packing.read g row2L2*Packing.read g row2L3*Packing.read g row2MExpr=
    Packing.read g qyShort*Packing.read g beamShort+
      ((4:ℤ):R)*Packing.read g tripleShort*Packing.read g mShort
  exact ze_scalar _ _ _ _ _ _ _ _ _ _ _ (Packing.read g pairShort) _ hb hm hy hp ht

theorem actual_center_one_row2_ordinary_AZ_residues
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    let d:=-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2
    ordinaryA 1 g (1:R) (archiveCleanForwardNumerator (559:R)) p d (2:Fin 3)=eval centerOneRow2AResidue g ∧
      2*ordinaryZ 1 g (1:R) p d (2:Fin 3)=eval centerOneRow2DResidue g := by
  have words : CenterOnePaidWordReads g (2:Fin 3) row2H row2E row2J :=
    actual_center_one_paid_word_reads f g root (2:Fin 3)
  have az:=actual_center_one_paid_AZ_of_word_reads f g (2:Fin 3) row2H row2E row2J words
  have hm : Packing.read g row2MExpr=Packing.read g mShort := gateRead f g root _ mGate m_check
  have ht : Packing.read g row2TExpr=Packing.read g tShort := gateRead f g root _ tGate t_check
  have hb : Packing.read g (centerOneBEExpr row2Q row2Y row2N)=Packing.read g beamShort :=
    (row2_be_split g hm ht).trans (gateRead f g root _ beamGate beam_check)
  have hq : Packing.read g row2QSq=Packing.read g qSqShort := gateRead f g root _ qSqGate qsq_check
  have hn : Packing.read g row2NSq=Packing.read g nSqShort := gateRead f g root _ nSqGate nsq_check
  have hf : Packing.read g (centerOneForwardExpr row2P.x row2Q)=Packing.read g forwardShort :=
    (row2_forward_split g hq hn).trans (gateRead f g root _ forwardGate forward_check)
  have ha : Packing.read g (centerOneOrdinaryAExpr row2P row2N)=Packing.read g row2AExpr := by
    change Packing.read g (centerOneForwardExpr row2P.x row2Q)*
      Packing.read g (centerOneBEExpr row2Q row2Y row2N)=Packing.read g forwardShort*Packing.read g beamShort
    rw [hf,hb]
  have hy : Packing.read g row2QY=Packing.read g qyShort := gateRead f g root _ qyGate qy_check
  have hp : Packing.read g row2Pair=Packing.read g pairShort := gateRead f g root _ pairGate pair_check
  have hv : Packing.read g row2Triple=Packing.read g tripleShort :=
    gateRead f g root _ tripleGate triple_check
  have hd:=row2_double_z_split g hb hm hy hp hv
  exact ⟨az.1.trans (ha.trans (gateRead f g root row2AExpr aGate a_check)),
    az.2.trans (hd.trans (gateRead f g root row2DExpr dGate d_check))⟩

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


def mass(j):
    need(1<=j<=8,"mass index outside terminal scope")
    n,r=divmod(40320,math.factorial(j))
    need(r==0,"mass not integral")
    return n


def derive_row2(raw,suffix,h):
    r0,r1,r2=map(atom,raw)
    s0,s1,s2=map(atom,suffix)
    x,one=atom([0,1]),atom([1])
    ga=(559**3*558**2*557)%P
    p0x,p0z=sc(560,x),one
    p1x,p1z=sc(1119,x),one
    n,z=mul(x,sub(sc(ga,r1),sc(556,r0))),r0
    d=mul(x,r2)

    def word(t):
        def u(j):
            return add(sub(sc((j+1)*(j+2),mul(s0,t[j+2])),sc(j+1,mul(s1,t[j+1]))),mul(s2,t[j]))

        return add(sub(sc(2,mul(p0z,p1z,u(2))),mul(add(mul(p0z,p1x),mul(p0x,p1z)),u(1))),
                   mul(p0x,p1x,u(0)))

    H=word([atom([0,2*mass(j+3),-2*mass(j+2)]) for j in range(5)])
    E=word([atom([0,2*mass(j+2)]) for j in range(5)])
    J=word([atom([-2*mass(j+4),0,0,2*mass(j+1)]) for j in range(5)])
    proof={}
    q,y=mul(x,z),sub(z,n)

    def keep(key,expr):
        proof[key]=certificate(key,expr,h)
        return atom(proof[key]["residue"])

    M=keep("M",mul(r0,H))
    T=keep("T",add(mul(r0,J),mul(d,E)))
    B=keep("BE",sub(mul(sub(add(sc(-44,q),sc(24,y)),sc(24,d)),M),mul(sub(sc(24,q),sc(12,y)),T)))
    QS=keep("QS",mul(q,q))
    NS=keep("NS",mul(n,n))
    F=keep("F",add(mul(QS,add(sc(-3360,q),sc(30,n))),mul(NS,sub(sc(8343,q),sc(2226,n)))))
    keep("A",mul(F,B))
    qy=keep("QY",mul(q,y))
    pair=keep("P12",mul(sub(y,q),sub(y,sc(2,q))))
    triple=keep("P123",mul(pair,sub(y,sc(3,q))))
    keep("D",add(mul(qy,B),mul(sc(4,triple),M)))
    need(tuple(proof)==ORDER,"not exactly eleven ordered gate receipts")
    return proof


def emit_data(proof):
    specs=(("M","mGate",None),("T","tGate",None),("BE","beamGate",None),
           ("QS","qSqGate",None),("NS","nSqGate",None),("F","forwardGate",None),("A","aGate","A"),
           ("QY","qyGate",None),("P12","pairGate",None),("P123","tripleGate",None),("D","dGate","D"))
    out=[]
    for key,name,export in specs:
        c=proof[key]
        rem=str(blocks(c["residue"]))
        if export:
            out += [f"def centerOneRow2{export}ResidueBlocks : List ZP := {rem}",
                    f"def centerOneRow2{export}Residue : ZP := centerOneRow2{export}ResidueBlocks.flatten"]
            rem=f"centerOneRow2{export}ResidueBlocks"
        out.append(f"private def {name} : Row2Gate :=")
        out.append(f"  ⟨{c['radix']},{rem},{blocks(c['quotient'])},{blocks(c['carry'])}⟩")
        out.append("")
    return "\n".join(out)


def main():
    need(len(sys.argv)==4,"usage: generate-center-one-row2.py ROOT PINNED_AUDIT_RECEIPT ABSENT_OUTPUT")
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
         "stock row2 opening selectors are not (0,1)")
    h=literal(text[PF+"H1Factor.lean"],"monicComplement","ZP",(34,))
    need(h[-1]==1,"original modulus is not monic")
    proof=derive_row2(raw,suff,h)

    lean=LEAN.replace("@@DATA@@",emit_data(proof)).encode("utf-8")
    order=f"{sha(lean)}  {LEAF}\n".encode("utf-8")
    rec={"target":"one actual center-one ordinary row2: compact M/T to A and 2Z",
         "ordinary_row_index":2,"opening_selector_pair":[0,1],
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
