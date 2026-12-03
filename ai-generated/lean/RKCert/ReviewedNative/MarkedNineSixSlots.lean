module

public import RKCert.ReviewedNative.MarkedNineAffineFit
public import RKCert.ReviewedNative.SixAffineProducts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The centered sum is a finite sum of literal six-factor products.
Its degree may be six until the seven evaluations are compared. -/
namespace RKResearch.Certified.MarkedQuadrature.NineFit
open scoped BigOperators

inductive Slot where
  | mass : Fin 9→Slot
  | mark : Fin 9→Slot

def atSix {X : Type*} (a b c d e f : X) (j : Fin 6) : X :=
  match j.val with
  | 0=>a | 1=>b | 2=>c | 3=>d | 4=>e | _=>f

def slots (i : Fin 9) : Fin 6→Slot :=
  match i.val with
  | 0=>atSix (.mass 0) (.mass 4) (.mass 5) (.mass 6) (.mass 7) (.mass 8)
  | 1=>atSix (.mass 1) (.mass 4) (.mass 5) (.mass 6) (.mass 7) (.mass 8)
  | 2=>atSix (.mass 2) (.mass 4) (.mass 5) (.mass 6) (.mass 7) (.mass 8)
  | 3=>atSix (.mass 3) (.mass 4) (.mass 5) (.mass 6) (.mass 7) (.mass 8)
  | 4=>atSix (.mark 4) (.mark 4) (.mass 5) (.mass 6) (.mass 7) (.mass 8)
  | 5=>atSix (.mark 5) (.mark 5) (.mass 4) (.mass 6) (.mass 7) (.mass 8)
  | 6=>atSix (.mark 6) (.mark 6) (.mass 4) (.mass 5) (.mass 7) (.mass 8)
  | 7=>atSix (.mark 7) (.mark 7) (.mass 4) (.mass 5) (.mass 6) (.mass 8)
  | _=>atSix (.mark 8) (.mark 8) (.mass 4) (.mass 5) (.mass 6) (.mass 7)

def choose {X : Type*} (w h : Fin 9→X) : Slot→X
  | .mass i=>w i
  | .mark i=>h i

variable {K : Type*} [Field K]

def multiplier (a : Fin 9) (c e : Fin 9→K) (k : ℕ) (i : Fin 9) : K:=
  (c i-c a)*c i^k*(if i∈late then 1 else e i^2)

theorem slots_product (w h : Fin 9→K) (i : Fin 9) :
    (∏ j,choose w h (slots i j))=
    if i∈late then h i^2*(∏j∈late.erase i,w j) else w i*(∏j∈late,w j) := by
  have er5 : ({4,5,6,7,8}:Finset (Fin 9)).erase 5={4,6,7,8}:=by decide
  have er6 : ({4,5,6,7,8}:Finset (Fin 9)).erase 6={4,5,7,8}:=by decide
  have er7 : ({4,5,6,7,8}:Finset (Fin 9)).erase 7={4,5,6,8}:=by decide
  have er8 : ({4,5,6,7,8}:Finset (Fin 9)).erase 8={4,5,6,7}:=by decide
  fin_cases i <;> norm_num [Fin.prod_univ_succ,slots,atSix,choose,late,er5,er6,er7,er8,Finset.prod_insert] <;> ring

theorem choose_affine (u d m n : Fin 9→K) (t : K) (s : Slot) :
    choose u m s+t*choose d n s=choose (affine u d t) (affine m n t) s := by
  cases s <;> rfl

theorem square_as_six (a : Fin 9) (c e u d m n : Fin 9→K) (k : ℕ) (t : K) :
    SixAffineProducts.read (multiplier a c e k) (fun i j=>choose u m (slots i j)) (fun i j=>choose d n (slots i j)) t=
      squareTerms late a c e (affine u d t) (affine m n t) k := by
  unfold SixAffineProducts.read squareTerms
  apply Finset.sum_congr rfl
  intro i _
  simp only [choose_affine,slots_product,multiplier]
  by_cases rep : i=a
  · subst i
    simp
  · rw [ite_eq_right rep]
    by_cases head : i∈late
    · simp only [ite_eq_left head,mul_one]
    · simp only [ite_eq_right head]
      ring

theorem seven_original_squares [CharZero K] (a : Fin 9) (c e u d m n : Fin 9→K) (k : ℕ) (q : Fin 6→K)
    (samples : ∀j : Fin 7,squareTerms late a c e (affine u d (j.val:K)) (affine m n (j.val:K)) k=
      SixAffineProducts.powerRead q (j.val:K)) (t : K) :
    squareTerms late a c e (affine u d t) (affine m n t) k=SixAffineProducts.powerRead q t := by
  rw [←square_as_six]
  exact SixAffineProducts.seven_samples _ _ _ q (fun i=>(square_as_six a c e u d m n k _).trans (samples i)) t

end RKResearch.Certified.MarkedQuadrature.NineFit
