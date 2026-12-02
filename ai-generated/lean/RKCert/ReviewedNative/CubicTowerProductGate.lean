module

public import RKCert.ReviewedNative.IntegerPackedQuotientDecode
public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! A single certified sum of products in a cubic-over-univariate tower.
The rational denominators are checked separately from all three integral
coefficient equalities. All semantic equalities are valid at the fixed
root pair in every characteristic-zero field. -/
namespace RKResearch.Certified.CubicTowerProductGate

open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

structure Atom where
  denominator : Nat
  a : ZP
  b : ZP
  c : ZP

structure Term where
  scalar : Int
  left : Atom
  right : Atom

structure Triple where
  a : Expr
  b : Expr
  c : Expr

def Triple.zero : Triple := ⟨.atom [],.atom [],.atom []⟩
def Triple.add (u v : Triple) : Triple := ⟨.plus u.a v.a,.plus u.b v.b,.plus u.c v.c⟩
def Triple.scale (s : Int) (u : Triple) : Triple := ⟨.coeff s u.a,.coeff s u.b,.coeff s u.c⟩

def mp (u v : ZP) : Expr := .times (.atom u) (.atom v)

def times (u v : Atom) : Triple :=
  let m3 := Expr.plus (mp u.b v.c) (mp u.c v.b)
  let m4 := mp u.c v.c
  ⟨.plus (mp u.a v.a) (.plus (.coeff (-4) m3) (.coeff (-24) m4)),
    .plus (.plus (mp u.a v.b) (mp u.b v.a)) (.plus (.coeff (-3) m3) (.coeff (-22) m4)),
    .plus (.plus (mp u.a v.c) (.plus (mp u.b v.b) (mp u.c v.a)))
      (.plus (.coeff 6 m3) (.coeff 33 m4))⟩

def clearTerm (N : Nat) (t : Term) : Triple :=
  (times t.left t.right).scale ((N/(t.left.denominator*t.right.denominator) : Nat) * t.scalar)

def clear (N : Nat) : List Term → Triple
  | [] => .zero
  | t::ts => (clearTerm N t).add (clear N ts)

def goodDen (N : Nat) (t : Term) : Bool :=
  decide (0<t.left.denominator ∧ 0<t.right.denominator ∧ t.left.denominator*t.right.denominator ∣ N)

def covered (mul slots : Nat) (modulus : ZP) (u : Triple) (i j k : Nat) : Bool :=
  decodedCheck (2^i) slots (.coeff mul u.a) modulus &&
   (decodedCheck (2^j) slots (.coeff mul u.b) modulus &&
    decodedCheck (2^k) slots (.coeff mul u.c) modulus)

variable {K : Type*} [Field K]

def Atom.numer (v : Atom) (x z : K) : K :=
  eval v.a x + z*eval v.b x + z^2*eval v.c x

def Atom.value (v : Atom) (x z : K) : K := v.numer x z / (v.denominator : K)
def Term.value (t : Term) (x z : K) : K :=
  (t.scalar : K) * t.left.value x z * t.right.value x z

def Triple.read (u : Triple) (x z : K) : K :=
  Packing.read x u.a + z*Packing.read x u.b + z^2*Packing.read x u.c

theorem Triple.read_add (u v : Triple) (x z : K) :
    (u.add v).read x z = u.read x z + v.read x z := by
  simp only [Triple.add,Triple.read,Packing.read]
  ring

theorem Triple.read_scale (s : Int) (u : Triple) (x z : K) :
    (u.scale s).read x z = (s:K)*u.read x z := by
  simp only [Triple.scale,Triple.read,Packing.read]
  ring

/-- Literal reduction of the cubic and quartic powers of the second generator. -/
theorem times_read (u v : Atom) (x z : K) (hz : z^3-6*z^2+3*z+4=0) :
    (times u v).read x z = u.numer x z * v.numer x z := by
  have h4 : z^4-33*z^2+22*z+24=0 := by linear_combination (z+6)*hz
  simp only [times,Triple.read,mp,Packing.read,Atom.numer]
  push_cast
  linear_combination -(eval u.b x*eval v.c x+eval u.c x*eval v.b x)*hz -
    (eval u.c x*eval v.c x)*h4

variable [CharZero K]

theorem den_value (u : Atom) (x z : K) (h : 0<u.denominator) :
    (u.denominator:K) * u.value x z = u.numer x z := by
  have hn : (u.denominator:K)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h)
  exact mul_div_cancel₀ _ hn

theorem clearTerm_read (N : Nat) (t : Term) (x z : K) (hz : z^3-6*z^2+3*z+4=0)
    (hd : goodDen N t=true) : (clearTerm N t).read x z=(N:K)*t.value x z := by
  obtain ⟨hl,hr,hp⟩ := of_decide_eq_true hd
  have ds := Nat.div_mul_cancel hp
  have dc : ((N/(t.left.denominator*t.right.denominator) : Nat) : K) *
      ((t.left.denominator:K)*(t.right.denominator:K)) = (N:K) := by
    exact_mod_cast ds
  simp only [clearTerm,Triple.read_scale,times_read _ _ _ _ hz,Int.cast_mul,Int.cast_natCast]
  rw [← den_value t.left x z hl,← den_value t.right x z hr,← dc]
  simp only [Term.value]
  ring

def listValue (ts : List Term) (x z : K) : K := (ts.map fun t => t.value x z).sum

theorem clear_read (N : Nat) (ts : List Term) (x z : K) (hz : z^3-6*z^2+3*z+4=0)
    (hd : ts.all (goodDen N) = true) : (clear N ts).read x z = (N:K)*listValue ts x z := by
  induction ts with
  | nil => simp [clear,Triple.zero,Triple.read,Packing.read,eval,listValue]
  | cons t ts ih =>
    obtain ⟨ht,hr⟩ := Bool.and_eq_true_iff.mp hd
    rw [clear,Triple.read_add,clearTerm_read _ _ _ _ hz ht,ih hr]
    simp [listValue,mul_add]

theorem of_covered (N mul slots : Nat) (modulus : ZP) (ts : List Term)
    (i j k : Nat) (x z : K) (hx : eval modulus x=0) (hz : z^3-6*z^2+3*z+4=0)
    (hN : 0<N) (hm : 0<mul) (hd : ts.all (goodDen N) = true)
    (hc : covered mul slots modulus (clear N ts) i j k=true) :
    listValue ts x z = 0 := by
  obtain ⟨ha,hbc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb,he⟩ := Bool.and_eq_true_iff.mp hbc
  have unit : (mul:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have un : (N:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have kill (e : Expr) (h : Packing.read x (.coeff (mul : Int) e)=0) : Packing.read x e=0 := by
    simpa only [Packing.read,Int.cast_natCast,mul_eq_zero,unit,false_or] using h
  have z0 := kill _ (read_eq_zero_of_decoded x hx ha)
  have z1 := kill _ (read_eq_zero_of_decoded x hx hb)
  have z2 := kill _ (read_eq_zero_of_decoded x hx he)
  have h := clear_read N ts x z hz hd
  simp only [Triple.read,z0,z1,z2,mul_zero,add_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left un

end RKResearch.Certified.CubicTowerProductGate
