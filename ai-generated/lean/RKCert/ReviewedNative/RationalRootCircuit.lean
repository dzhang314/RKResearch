module

public import RKCert.ReviewedNative.IntegerPackedQuotientDecode
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.IntegerPolyRootReplay.RationalCircuit
open Packing

/-- An integer polynomial divided only by a specified positive integer. -/
structure Atom where
  polynomial : ZP
  denominator : Nat

def Atom.value {K : Type*} [Field K] (a : Atom) (x : K) : K :=
  eval a.polynomial x/(a.denominator:K)

/-- A sum carries a proposed common denominator. The checker verifies both
divisibilities. Products introduce no algebraic pointwise denominators. -/
inductive Term
  | atom (a : Atom)
  | plus (scale : Nat) (l r : Term)
  | times (l r : Term)
  | coeff (a : Int) (t : Term)

def den : Term→Nat
  | .atom a=>a.denominator
  | .plus d _ _=>d
  | .times l r=>den l*den r
  | .coeff _ t=>den t

def num : Term→Expr
  | .atom a=>.atom a.polynomial
  | .plus d l r=>.plus (.coeff (d/den l) (num l)) (.coeff (d/den r) (num r))
  | .times l r=>.times (num l) (num r)
  | .coeff z t=>.coeff z (num t)

def ok : Term→Bool
  | .atom a=>decide (a.denominator≠0)
  | .plus d l r=>ok l && ok r && decide (d≠0 ∧ d/den l*den l=d ∧ d/den r*den r=d)
  | .times l r=>ok l && ok r
  | .coeff _ t=>ok t

variable {K : Type*} [Field K] [CharZero K]

def value (x : K) : Term→K
  | .atom a=>a.value x
  | .plus _ l r=>value x l+value x r
  | .times l r=>value x l*value x r
  | .coeff z t=>(z:K)*value x t

omit [CharZero K] in
theorem natural_scale {a b c : Nat} (eq : a*b=c) (t : K) : (a:K)*((b:K)*t)=(c:K)*t := by
  rw [←mul_assoc,←Nat.cast_mul,eq]

theorem sound (x : K) (t : Term) (valid : ok t=true) :
    den t≠0 ∧ read x (num t)=(den t:K)*value x t := by
  induction t with
  | atom a =>
    have hn : a.denominator≠0:=of_decide_eq_true valid
    refine ⟨hn,?_⟩
    change eval a.polynomial x=(a.denominator:K)*(eval a.polynomial x/(a.denominator:K))
    field_simp [Nat.cast_ne_zero.mpr hn]
  | plus d l r il ir =>
    obtain ⟨hlr,cv⟩:=Bool.and_eq_true_iff.mp valid
    obtain ⟨hl,hr⟩:=Bool.and_eq_true_iff.mp hlr
    have chk : d≠0 ∧ d/den l*den l=d ∧ d/den r*den r=d:=of_decide_eq_true cv
    refine ⟨chk.1,?_⟩
    change (((d/den l:Nat):Int):K)*read x (num l)+(((d/den r:Nat):Int):K)*read x (num r)=_
    rw [(il hl).2,(ir hr).2]
    simp only [Int.cast_natCast,natural_scale chk.2.1,natural_scale chk.2.2,den,value,mul_add]
  | times l r il ir =>
    obtain ⟨hl,hr⟩:=Bool.and_eq_true_iff.mp valid
    refine ⟨Nat.mul_ne_zero (il hl).1 (ir hr).1,?_⟩
    change read x (num l)*read x (num r)=((den l*den r:Nat):K)*(value x l*value x r)
    rw [(il hl).2,(ir hr).2,Nat.cast_mul]
    ring
  | coeff z t ih =>
    have old:=ih valid
    refine ⟨old.1,?_⟩
    change (z:K)*read x (num t)=(den t:K)*((z:K)*value x t)
    rw [old.2,mul_left_comm]

theorem zero_of_check {P : ZP} {base slots : Nat} (t : Term) (x : K)
    (root : eval P x=0) (valid : ok t=true) (paid : decodedCheck base slots (num t) P=true) :
    value x t=0 := by
  obtain ⟨hn,h⟩:=sound x t valid
  have hz:=read_eq_zero_of_decoded x root paid
  rw [h] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn)

end RKResearch.Certified.IntegerPolyRootReplay.RationalCircuit
