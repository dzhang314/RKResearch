module

public import RKCert.ReviewedNative.Chronological.DIRKPolynomialContinuationRows

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

public section

/-! # The six-input nondegenerate proportional DIRK opening

This client applies scalar continuation to successive independent rows.
It keeps the paid live sample set explicit at each continuation degree.
-/
namespace RKResearch.Certified.Graded.Chronological

open Polynomial
open scoped BigOperators Polynomial

variable {K : Type*} [Field K]

/-- The nondegenerate proportional-error opening pays the exact model
recurrence. This is separate from proving which samples are live. -/
private theorem model_of_proportional_head {m : ℕ} (s : Fin (m+2) → K) (w a : Fin (m+1) → K)
    (t d μ : K) :
    let x (k : Fin (m+1)) : K := ((k.val+2 : ℕ) : K)
    (∀ k, s k.succ = t*s k.castSucc+w k) →
    (∀ k, s k.succ = x k*(d*s k.castSucc+a k)) →
    (∀ k, a k = μ*w k) →
    (∀ k, x k*(d-μ*t)*s k.castSucc = (1-μ*x k)*s k.succ) ∧
      (d-μ*t ≠ 0 → ∀ k, x k*s k.castSucc = ((d-μ*t)⁻¹ + (-μ*(d-μ*t)⁻¹)*x k)*s k.succ) := by
  dsimp only
  intro clock primitive same
  let x (k : Fin (m+1)) : K := ((k.val+2 : ℕ) : K)
  have relation (k : Fin (m+1)) : x k*(d-μ*t)*s k.castSucc = (1-μ*x k)*s k.succ := by
    have wEq : w k = s k.succ-t*s k.castSucc := by linear_combination -clock k
    have e : s k.succ = x k*(d*s k.castSucc+a k) := primitive k
    rw [same k, wEq] at e
    linear_combination -e
  refine ⟨relation, fun nz k => ?_⟩
  apply mul_right_cancel₀ nz
  linear_combination relation k - ((1-μ*x k)*s k.succ)*inv_mul_cancel₀ nz

/-- A zero outgoing read forces the preceding read to be zero. Only the
first three reads are needed to prevent such zeros in the suffix. Here
the largest incoming label is m+3. -/
private theorem live_suffix_of_first_three {m p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : m+3 ≤ p)
    (s : Fin (m+3) → K) {κ μ : K} (κnz : κ ≠ 0)
    (firstThree : ¬ (s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 0))
    (row : ∀ i : Fin (m+2), ((i.val+2 : ℕ) : K)*κ*s i.castSucc =
      (1-μ*((i.val+2 : ℕ) : K))*s i.succ) :
    ∀ k : Fin (m+3), 2 ≤ k.val → s k ≠ 0 := by
  have back (i : Fin (m+2)) (z : s i.succ = 0) : s i.castSucc = 0 := by
    have bound : i.val+2 ≤ p := by have := i.isLt; omega
    have eq := row i
    rw [z, mul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (units _ (by omega) bound) κnz)
  have earlier (k : Fin (m+3)) : s k = 0 → ∀ j ≤ k, s j = 0 := by
    induction k using Fin.induction with
    | zero =>
      intro zero j hj
      have atZero : j = 0 := le_antisymm hj (Fin.zero_le _)
      exact atZero.symm ▸ zero
    | succ i ih =>
      intro z j hj
      rcases hj.lt_or_eq with lt | rfl
      · apply ih (back i z) j
        change j.val ≤ i.val
        change j.val < i.val+1 at lt
        omega
      · exact z
  intro k hk zero
  have one : (1 : Fin (m+3)).val = 1 := by simp
  have two : (2 : Fin (m+3)).val = 2 := by
    change 2 % (m+3) = 2
    exact Nat.mod_eq_of_lt (by omega)
  exact firstThree ⟨earlier k zero 0 (Fin.zero_le _),
    earlier k zero 1 (by change (1 : Fin (m+3)).val ≤ k.val; omega),
    earlier k zero 2 (by change (2 : Fin (m+3)).val ≤ k.val; omega)⟩

/-- Four independent compressed rows are impossible in the six-input
nondegenerate proportional case. The primitive taps for row i.succ
are indexed by precisely its preceding rows. The hypotheses concern
the already compressed bank, not the existence of such a bank. -/
theorem no_four_rows_in_proportional_six {p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : 7 ≤ p)
    (r : Fin 4 → Fin 6 → K) (ind : LinearIndependent K r)
    (t d μ : K) (w a : Fin 5 → K) (nondegenerate : d-μ*t ≠ 0)
    (y h b : Fin 3 → K) (tap : (i : Fin 3) → Fin (i.val+1) → K)
    (zeroClock : ∀ i, y i = 0 → t*b i ≠ 0) :
    let x (k : Fin 6) : K := ((k.val+2 : ℕ) : K)
    let s := r 0
    let before (i : Fin 3) (j : Fin (i.val+1)) : Fin 4 :=
      ⟨j.val, by have := i.isLt; have := j.isLt; omega⟩
    (¬ (s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 0)) →
    (∀ k : Fin 5, s k.succ = t*s k.castSucc+w k) →
    (∀ k : Fin 5, s k.succ = x k.castSucc*(d*s k.castSucc+a k)) →
    (∀ k : Fin 5, a k = μ*w k) →
    (∀ (i : Fin 3) (k : Fin 6), x k*(h i*r i.succ k+∑ j, tap i j*r (before i j) k) =
      y i*r i.succ k-t*b i*s k) →
    (∀ (i : Fin 3) (k : Fin 5), r i.succ k.succ =
      y i*r i.succ k.castSucc+b i*(s k.succ-t*s k.castSucc)) →
    False := by
  dsimp only
  intro firstThree firstClock firstPrimitive proportional primitive clock
  let x (k : Fin 6) : K := ((k.val+2 : ℕ) : K)
  let s := r 0
  let before (i : Fin 3) (j : Fin (i.val+1)) : Fin 4 :=
    ⟨j.val, by have := i.isLt; have := j.isLt; omega⟩
  let γ := (d-μ*t)⁻¹
  let δ := -μ*γ
  obtain ⟨head, model⟩ := model_of_proportional_head (m := 4) s w a t d μ
    firstClock firstPrimitive proportional
  have paidModel := model nondegenerate
  have suffix := live_suffix_of_first_three (m := 3) units (by omega : 3+3 ≤ p)
    s nondegenerate firstThree head
  have extend (q : ℕ) (qp : q ≤ 2) (P : Fin (q+1) → K[X])
      (base : P 0 = 1) (bound : ∀ j, (P j).natDegree ≤ q)
      (previous : ∀ (j : Fin (q+1)) (k : Fin 6),
        r (before ⟨q, by omega⟩ j) k = (P j).eval (x k)*s k)
      (S : Finset (Fin 5)) (size : q+2 < S.card) (live : ∀ j ∈ S, s j.succ ≠ 0) :
      let i : Fin 3 := ⟨q, by omega⟩
      ∃ R : K[X], R.natDegree = q+1 ∧ (∀ k, r i.succ k = R.eval (x k)*s k) ∧
        y i*δ = 1 ∧ (0 < q → γ/δ = ((q+1 : ℕ) : K)) := by
    dsimp only
    let i : Fin 3 := ⟨q, by omega⟩
    let lift (j : Fin (q+2)) : Fin 4 := ⟨j.val, by have := j.isLt; omega⟩
    let u := r ∘ lift
    let z := u (Fin.last (q+1))
    have independent : LinearIndependent K u :=
      ind.comp lift (fun _ _ e => Fin.ext (congrArg (fun j : Fin 4 => j.val) e))
    have rowOld (j : Fin (q+1)) (k : Fin 6) : u j.castSucc k = (P j).eval (x k)*s k := previous j k
    have rowNew (k : Fin 6) : x k*(h i*z k+∑ j, tap i j*u j.castSucc k) = y i*z k-t*b i*s k :=
      primitive i k
    have newClock (k : Fin 5) : z k.succ = y i*z k.castSucc+b i*(s k.succ-t*s k.castSucc) :=
      clock i k
    obtain ⟨_, relation, R, degree, fits, _, ratio⟩ :=
      polynomial_continuation_of_rows (m := 4) units pay s u independent P bound
        (tap i) (y i) (h i) t (b i) γ δ S size live
        (fun z => by simpa [base] using zeroClock i z) rowOld rowNew paidModel newClock
    refine ⟨R, degree, fits, relation, fun positive => ratio (Or.inr ?_)⟩
    rw [base, degree_one]
    exact WithBot.coe_lt_coe.mpr positive

  let S₁ : Finset (Fin 5) := Finset.univ.erase 0
  have card₁ : S₁.card = 4 := by
    simp only [S₁, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have live₁ (i : Fin 5) (hi : i ∈ S₁) : s i.succ ≠ 0 := by
    have nonzero : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have val : i.val ≠ 0 := fun z => nonzero (Fin.ext z)
    exact suffix i.succ (by rw [Fin.val_succ]; omega)

  let S₀ := S₁.erase (4 : Fin 5)
  have card₀ : S₀.card = 3 := by
    rw [show S₀ = S₁.erase (4 : Fin 5) from rfl,
      Finset.card_erase_of_mem (show (4 : Fin 5) ∈ S₁ by decide), card₁]
  let P₀ : Fin 1 → K[X] := fun _ => 1
  have old₀ (j : Fin 1) (k : Fin 6) : r (before 0 j) k = (P₀ j).eval (x k)*s k := by
    rw [Fin.eq_zero j]
    simp [P₀, s, before]
  obtain ⟨L, affine, affineFit, _, _⟩ :=
    extend 0 (by decide) P₀ rfl (fun j => by simp [P₀]) old₀ S₀ (by rw [card₀]; decide)
      (fun i hi => live₁ i (Finset.mem_of_mem_erase hi))

  let P₁ : Fin 2 → K[X] := Fin.cases 1 (fun _ => L)
  have cap₁ (j : Fin 2) : (P₁ j).natDegree ≤ 1 := by
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [P₁]
    · exact affine.le
  have old₁ (j : Fin 2) (k : Fin 6) : r (before 1 j) k = (P₁ j).eval (x k)*s k := by
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [P₁, s, before]
    · rw [Fin.eq_zero j]
      exact affineFit k
  obtain ⟨Q, quadratic, quadraticFit, clock₁, ratio₁⟩ :=
    extend 1 (by decide) P₁ rfl cap₁ old₁ S₁ (by rw [card₁]; decide) live₁

  have δnz : δ ≠ 0 := by intro z; simp only [z, mul_zero, zero_ne_one] at clock₁
  have ratioTwo : γ/δ = 2 := ratio₁ (by decide)
  have γtwo : γ = 2*δ := (div_eq_iff δnz).mp ratioTwo
  have s₂ : s 1 ≠ 0 := by
    intro z
    have e : (3 : K)*s 1 = (γ+δ*3)*s 2 := paidModel (1 : Fin 5)
    rw [z, mul_zero, γtwo, show (2 : K)*δ+δ*3 = 5*δ by ring] at e
    exact mul_ne_zero (mul_ne_zero (units 5 (by decide) (by omega)) δnz)
      (suffix 2 (by decide)) e.symm
  have live₂ (i : Fin 5) (_ : i ∈ Finset.univ) : s i.succ ≠ 0 := by
    by_cases iz : i = 0
    · subst i
      exact s₂
    · exact live₁ i (Finset.mem_erase.mpr ⟨iz, Finset.mem_univ _⟩)
  let P₂ : Fin 3 → K[X] := Fin.cases 1 (Fin.cases L (fun _ => Q))
  have cap₂ (j : Fin 3) : (P₂ j).natDegree ≤ 2 := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j
    · simp [P₂]
    · exact affine.le.trans (by decide)
    · exact quadratic.le
  have old₂ (j : Fin 3) (k : Fin 6) : r (before 2 j) k = (P₂ j).eval (x k)*s k := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j' => ?_) j) j
    · simp [P₂, s, before]
    · exact affineFit k
    · rw [Fin.eq_zero j']
      exact quadraticFit k
  obtain ⟨_, _, _, _, ratio₂⟩ :=
    extend 2 (by decide) P₂ rfl cap₂ old₂ Finset.univ (by decide) live₂
  have ratioThree : γ/δ = 3 := ratio₂ (by decide)
  have inconsistent : (2 : K) = 3 := ratioTwo.symm.trans ratioThree
  apply one_ne_zero (α := K)
  linear_combination -inconsistent

end RKResearch.Certified.Graded.Chronological
