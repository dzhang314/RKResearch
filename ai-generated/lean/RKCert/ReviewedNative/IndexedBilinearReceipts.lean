module

public import RKCert.ReviewedNative.CubicTowerProductGate
import Mathlib.Tactic.Ring

@[expose] public section

/-! An original matrix-coordinate formula may include a zero row, use
both orders of a product, or repeat a pair with opposite coefficients.
Comparing its integer monomial table with a packed-field certificate
preserves the value, over any commutative ring. -/
namespace RKResearch.Certified.IndexedBilinearReceipts

open CubicTowerProductGate

structure Monomial where
  coefficient : ℤ
  left : Nat
  right : Nat
deriving DecidableEq

variable {R : Type*} [CommRing R]

def Monomial.value (m : Monomial) (a : Nat → R) : R :=
  (m.coefficient : R)*a m.left*a m.right

def read (a : Nat → R) : List Monomial → R
  | [] => 0
  | m::ms => m.value a + read a ms

def addAt (c : ℤ) (i j : Nat) : List Monomial → List Monomial
  | [] => [⟨c,i,j⟩]
  | m::ms =>
    if m.left=i ∧ m.right=j then ⟨c+m.coefficient,i,j⟩::ms
    else m::addAt c i j ms

theorem read_addAt (a : Nat → R) (c : ℤ) (i j : Nat) (ms : List Monomial) :
    read a (addAt c i j ms)=(c:R)*a i*a j+read a ms := by
  induction ms with
  | nil => simp [addAt,read,Monomial.value]
  | cons m ms ih =>
    rw [addAt]
    split
    · rename_i eq
      obtain ⟨hl,hr⟩ := eq
      simp only [read,Monomial.value,Int.cast_add,hl,hr]
      ring
    · rw [read,ih,read]
      ring

def collect (nullIndex : Nat) : List Monomial → List Monomial
  | [] => []
  | m::ms =>
    if m.left=nullIndex ∨ m.right=nullIndex then collect nullIndex ms
    else if m.left≤m.right then addAt m.coefficient m.left m.right (collect nullIndex ms)
    else addAt m.coefficient m.right m.left (collect nullIndex ms)

theorem read_collect (a : Nat → R) (z : Nat) (hz : a z=0) (ms : List Monomial) :
    read a (collect z ms)=read a ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    by_cases dead : m.left=z ∨ m.right=z
    · rw [collect,ite_eq_left dead,ih,read]
      rcases dead with hl|hr
      · simp [Monomial.value,hl,hz]
      · simp [Monomial.value,hr,hz]
    · rw [collect,ite_eq_right dead]
      split
      · rw [read_addAt,ih,read]
        rfl
      · rw [read_addAt,ih,read]
        simp only [Monomial.value]
        ring

def Monomial.negate (m : Monomial) : Monomial := ⟨-m.coefficient,m.left,m.right⟩

theorem read_negate (a : Nat → R) (ms : List Monomial) :
    read a (ms.map Monomial.negate) = -read a ms := by
  induction ms with
  | nil => simp [read]
  | cons m ms ih =>
    simp only [List.map_cons,read,ih,Monomial.value,Monomial.negate,Int.cast_neg]
    ring

theorem read_append (a : Nat → R) (xs ys : List Monomial) :
    read a (xs++ys)=read a xs + read a ys := by
  induction xs with
  | nil => simp [read]
  | cons m ms ih => simp [read,ih,add_assoc]

def congruent (nullIndex : Nat) (actual paid : List Monomial) : Bool :=
  (collect nullIndex (actual++paid.map Monomial.negate)).all (fun m => decide (m.coefficient=0))

theorem read_zeroCoefficients (a : Nat → R) (xs : List Monomial)
    (h : xs.all (fun m => decide (m.coefficient=0))=true) : read a xs=0 := by
  induction xs with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    simp only [read,Monomial.value,of_decide_eq_true hl,Int.cast_zero,zero_mul,ih hr,add_zero]

theorem congruent_sound (a : Nat → R) (nullIndex : Nat) (hz : a nullIndex=0)
    (actual paid : List Monomial) (h : congruent nullIndex actual paid=true) :
    read a actual=read a paid := by
  have he := read_zeroCoefficients a _ h
  rw [read_collect a nullIndex hz,read_append,read_negate] at he
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using he)

def realize (pool : Nat → Atom) (m : Monomial) : Term :=
  ⟨m.coefficient,pool m.left,pool m.right⟩

theorem read_realize {K : Type*} [Field K] (pool : Nat → Atom) (x z : K) (xs : List Monomial) :
    listValue (xs.map (realize pool)) x z = read (fun i => (pool i).value x z) xs := by
  induction xs with
  | nil => simp [listValue,read]
  | cons m ms ih =>
    change (realize pool m).value x z + listValue (ms.map (realize pool)) x z =
      m.value (fun i => (pool i).value x z) + read (fun i => (pool i).value x z) ms
    rw [ih]
    rfl

/-- In particular, emitters may simplify or reorder a scalar gate, but the
equality with its unabridged source-role expression must be paid. -/
theorem actual_of_checked {K : Type*} [Field K] (pool : Nat → Atom) (x z : K) (nullIndex : Nat)
    (hz : (pool nullIndex).value x z=0) (actual paid : List Monomial)
    (ha : congruent nullIndex actual paid=true)
    (hc : listValue (paid.map (realize pool)) x z=0) : read (fun i => (pool i).value x z) actual=0 :=
  (congruent_sound _ nullIndex hz actual paid ha).trans ((read_realize pool x z paid).symm.trans hc)

end RKResearch.Certified.IndexedBilinearReceipts
