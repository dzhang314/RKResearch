module

public import RKCert.ReviewedNative.Chronological.DIRKPolynomialContinuationRows

import RKCert.ReviewedNative.ComplementaryMoments
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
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

/-- Twelve times the negative determinant of the three paid clock
reads. Index zero is the first outgoing input. -/
@[expose] def five_clock_delta (w : Fin 4 → K) : K :=
  w 0*w 2*w 3-3*(w 1)^2*w 3+2*w 1*(w 2)^2

private theorem five_clock_delta_factor {p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : 5 ≤ p)
    (s : Fin 5 → K) (t γ δ : K)
    (recurrence : ∀ j : Fin 4, ((j.val+2 : ℕ) : K)*s j.castSucc =
      (γ+δ*((j.val+2 : ℕ) : K))*s j.succ) :
    five_clock_delta (fun j => s j.succ-t*s j.castSucc) =
      -(s 4)^3*γ*(γ+4*δ)*(γ+5*δ)^2*(t*δ-1)^2/6000 := by
  have u2 : (2 : K) ≠ 0 := units 2 (by decide) (by omega)
  have u3 : (3 : K) ≠ 0 := units 3 (by decide) (by omega)
  have u4 : (4 : K) ≠ 0 := units 4 (by decide) (by omega)
  have u5 : (5 : K) ≠ 0 := units 5 (by decide) (by omega)
  have uD : (6000 : K) ≠ 0 := by
    rw [show (6000 : K) = 2^4*3*5^3 by norm_num]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ u2) u3) (pow_ne_zero _ u5)
  have r₀ : (2 : K)*s 0 = (γ+δ*2)*s 1 := recurrence 0
  have r₁ : (3 : K)*s 1 = (γ+δ*3)*s 2 := recurrence 1
  have r₂ : (4 : K)*s 2 = (γ+δ*4)*s 3 := recurrence 2
  have r₃ : (5 : K)*s 3 = (γ+δ*5)*s 4 := recurrence 3
  have e₀ : s 0 = (γ+δ*2)*s 1/2 := (eq_div_iff u2).mpr (by linear_combination r₀)
  have e₁ : s 1 = (γ+δ*3)*s 2/3 := (eq_div_iff u3).mpr (by linear_combination r₁)
  have e₂ : s 2 = (γ+δ*4)*s 3/4 := (eq_div_iff u4).mpr (by linear_combination r₂)
  have e₃ : s 3 = (γ+δ*5)*s 4/5 := (eq_div_iff u5).mpr (by linear_combination r₃)
  change (s 1-t*s 0)*(s 3-t*s 2)*(s 4-t*s 3)-3*(s 2-t*s 1)^2*(s 4-t*s 3)+
    2*(s 2-t*s 1)*(s 3-t*s 2)^2 = _
  rw [e₀,e₁,e₂,e₃]
  field_simp [u2,u3,u4,u5,uD]
  ring

/-- The paid 3×3 clock minor forces the head clock to be the inverse
slope of the proportional recurrence. No normalization of the last
profile entry is needed. -/
theorem five_clock_forced_of_singular {p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : 5 ≤ p)
    (s : Fin 5 → K) (t γ δ : K) (gammaNZ : γ ≠ 0)
    (live : ∀ j : Fin 5, 2 ≤ j.val → s j ≠ 0)
    (recurrence : ∀ j : Fin 4, ((j.val+2 : ℕ) : K)*s j.castSucc =
      (γ+δ*((j.val+2 : ℕ) : K))*s j.succ)
    (minor : five_clock_delta (fun j => s j.succ-t*s j.castSucc) = 0) :
    t*δ = 1 := by
  have g4 : γ+4*δ ≠ 0 := by
    intro z
    have eq : (4 : K)*s 2 = (γ+δ*4)*s 3 := recurrence 2
    rw [mul_comm δ 4,z,zero_mul] at eq
    exact mul_ne_zero (units 4 (by decide) (by omega)) (live 2 (by decide)) eq
  have g5 : γ+5*δ ≠ 0 := by
    intro z
    have eq : (5 : K)*s 3 = (γ+δ*5)*s 4 := recurrence 3
    rw [mul_comm δ 5,z,zero_mul] at eq
    exact mul_ne_zero (units 5 (by decide) (by omega)) (live 3 (by decide)) eq
  have uD : (6000 : K) ≠ 0 := by
    rw [show (6000 : K) = 2^4*3*5^3 by norm_num]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (units 2 (by decide) (by omega)))
      (units 3 (by decide) (by omega))) (pow_ne_zero _ (units 5 (by decide) pay))
  by_contra ht
  rw [five_clock_delta_factor units pay s t γ δ recurrence] at minor
  exact div_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (live 4 (by decide)))) gammaNZ) g4)
    (pow_ne_zero _ g5)) (pow_ne_zero _ (sub_ne_zero.mpr ht))) uD minor

/-- One supported successor in the degenerate proportional case
violates either the no-three condition or the same paid clock minor. -/
theorem five_degenerate_proportional_impossible {p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : 5 ≤ p)
    (s : Fin 5 → K) (t μ : K)
    (zeroRun : ∀ j : Fin 3, ¬
      (s j.castSucc.castSucc = 0 ∧ s j.succ.castSucc = 0 ∧ s j.succ.succ = 0))
    (zeroPair : t = 0 → ∀ j : Fin 4, ¬ (s j.castSucc = 0 ∧ s j.succ = 0))
    (degenerate : ∀ j : Fin 4, (1-μ*((j.val+2 : ℕ) : K))*s j.succ = 0)
    (minor : five_clock_delta (fun j => s j.succ-t*s j.castSucc) = 0) : False := by
  let n (j : Fin 4) : K := ((j.val+2 : ℕ) : K)
  have distinct : Function.Injective n := paid_natCast_injective units (fun j => j.val+2)
    (fun _ _ eq => Fin.ext (Nat.add_right_cancel eq)) (fun j => by have := j.isLt; omega)
  obtain ⟨k,live⟩ : ∃ j : Fin 4, s j.succ ≠ 0 := by
    by_contra! all
    exact zeroRun 1 ⟨all 0,all 1,all 2⟩
  have root (j : Fin 4) (nz : s j.succ ≠ 0) : μ*n j = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp (degenerate j)).resolve_right nz)).symm
  have muNZ : μ ≠ 0 := fun eq => one_ne_zero (by simpa only [eq,zero_mul] using (root k live).symm)
  have off (j : Fin 4) (neq : j ≠ k) : s j.succ = 0 := by
    by_contra nz
    exact neq (distinct (mul_left_cancel₀ muNZ ((root j nz).trans (root k live).symm)))
  have two : (2 : K) ≠ 0 := units 2 (by decide) (by omega)
  change (s 1-t*s 0)*(s 3-t*s 2)*(s 4-t*s 3)-3*(s 2-t*s 1)^2*(s 4-t*s 3)+
    2*(s 2-t*s 1)*(s 3-t*s 2)^2 = 0 at minor
  fin_cases k
  · exact zeroRun 2 ⟨off 1 (by decide),off 2 (by decide),off 3 (by decide)⟩
  · have z₁ : s 1 = 0 := off 0 (by decide)
    have z₃ : s 3 = 0 := off 2 (by decide)
    have z₄ : s 4 = 0 := off 3 (by decide)
    have nz : t ≠ 0 := fun t0 => zeroPair t0 3 ⟨z₃,z₄⟩
    rw [z₁,z₃,z₄] at minor
    have factor : 2*(s 2)^3*t^2 = 0 := by linear_combination minor
    exact mul_ne_zero (mul_ne_zero two (pow_ne_zero _ live)) (pow_ne_zero _ nz) factor
  · have z₁ : s 1 = 0 := off 0 (by decide)
    have z₂ : s 2 = 0 := off 1 (by decide)
    have z₄ : s 4 = 0 := off 3 (by decide)
    have aLive : s 0 ≠ 0 := fun z => zeroRun 0 ⟨z,z₁,z₂⟩
    have nz : t ≠ 0 := fun t0 => zeroPair t0 1 ⟨z₁,z₂⟩
    rw [z₁,z₂,z₄] at minor
    have factor : s 0*(s 3)^2*t^2 = 0 := by linear_combination minor
    exact mul_ne_zero (mul_ne_zero aLive (pow_ne_zero _ live)) (pow_ne_zero _ nz) factor
  · exact zeroRun 1 ⟨off 0 (by decide),off 1 (by decide),off 2 (by decide)⟩

/-- At five positive inputs, one three-read clock minor is the
extra payment that lets the proportional model reach degree two.
Both rows use the existing scalar continuation. -/
theorem no_three_rows_in_paid_proportional_five {p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : 6 ≤ p)
    (r : Fin 3 → Fin 5 → K) (ind : LinearIndependent K r)
    (t d : K) (w a : Fin 4 → K)
    (y h b : Fin 2 → K) (tap : (i : Fin 2) → Fin (i.val+1) → K)
    (zeroClock : ∀ i, y i = 0 → t*b i ≠ 0) :
    let x (k : Fin 5) : K := ((k.val+2 : ℕ) : K)
    let s := r 0
    let before (i : Fin 2) (j : Fin (i.val+1)) : Fin 3 :=
      ⟨j.val, by have := i.isLt; have := j.isLt; omega⟩
    (∀ j : Fin 3, ¬ (s j.castSucc.castSucc = 0 ∧
      s j.succ.castSucc = 0 ∧ s j.succ.succ = 0)) →
    (t = 0 → ∀ j : Fin 4, ¬ (s j.castSucc = 0 ∧ s j.succ = 0)) →
    (∀ k : Fin 4, s k.succ = t*s k.castSucc+w k) →
    (∀ k : Fin 4, s k.succ = x k.castSucc*(d*s k.castSucc+a k)) →
    ((∀ k, w k = 0) ∨ ∃ μ : K, ∀ k, a k = μ*w k) →
    five_clock_delta w = 0 →
    (∀ (i : Fin 2) (k : Fin 5), x k*(h i*r i.succ k+∑ j, tap i j*r (before i j) k) =
      y i*r i.succ k-t*b i*s k) →
    (∀ (i : Fin 2) (k : Fin 4), r i.succ k.succ =
      y i*r i.succ k.castSucc+b i*(s k.succ-t*s k.castSucc)) →
    False := by
  dsimp only
  intro noThree noPair firstClock firstPrimitive proportional minor primitive clock
  let x (k : Fin 5) : K := ((k.val+2 : ℕ) : K)
  let s := r 0
  let before (i : Fin 2) (j : Fin (i.val+1)) : Fin 3 :=
    ⟨j.val, by have := i.isLt; have := j.isLt; omega⟩
  have wEq : w = fun k => s k.succ-t*s k.castSucc := by
    funext k
    linear_combination -firstClock k
  have minor' : five_clock_delta (fun k => s k.succ-t*s k.castSucc) = 0 := by
    rw [←wEq]
    exact minor
  let S₀ := (Finset.univ : Finset (Fin 4)).erase 0
  have size₀ : 0+2 < S₀.card := by decide
  let P₀ : Fin 1 → K[X] := fun _ => 1
  let keep (j : Fin 2) : Fin 3 := j.castSucc
  let r₀ := r ∘ keep
  have ind₀ : LinearIndependent K r₀ := ind.comp keep (Fin.castSucc_injective 2)
  have prev₀ (i : Fin 1) (j : Fin 5) : r₀ i.castSucc j = (P₀ i).eval (x j)*s j := by
    rw [Fin.eq_zero i]
    simp [P₀,r₀,keep,s]
  have extend₀ (γ δ : K)
      (model : ∀ j : Fin 4, x j.castSucc*s j.castSucc = (γ+δ*x j.castSucc)*s j.succ)
      (live : ∀ j ∈ S₀, s j.succ ≠ 0) :
      y 0*δ = 1 ∧ ∃ Q : K[X], Q.natDegree = 1 ∧
        (∀ j, r 1 j = Q.eval (x j)*s j) ∧ (t*δ=1 → γ/δ=1) := by
    obtain ⟨_,prod,Q,degree,fit,_,ratio⟩ := polynomial_continuation_of_rows (m:=3) (q:=0)
      units pay s r₀ ind₀ P₀ (fun i => by simp [P₀]) (tap 0)
      (y 0) (h 0) t (b 0) γ δ S₀ size₀ live
      (fun yz => by simpa only [P₀, eval_one, mul_one] using zeroClock 0 yz)
      prev₀ (primitive 0) model (clock 0)
    exact ⟨prod,Q,degree,fit,fun eq => by
      simpa only [Nat.zero_add,Nat.cast_one] using ratio (Or.inl eq)⟩
  rcases proportional with exactClock | ⟨μ,proportional⟩
  · have geom (k : Fin 4) : s k.succ = t*s k.castSucc := by
      simpa only [exactClock k,add_zero] using firstClock k
    have tnz : t ≠ 0 := by
      intro z
      have next (k : Fin 4) : s k.succ = 0 := by rw [geom,z,zero_mul]
      exact noThree 1 ⟨next 0,next 1,next 2⟩
    have start : s 0 ≠ 0 := by
      intro z
      have z₁ : s 1 = 0 := by rw [show s 1=t*s 0 from geom 0,z,mul_zero]
      have z₂ : s 2 = 0 := by rw [show s 2=t*s 1 from geom 1,z₁,mul_zero]
      exact noThree 0 ⟨z,z₁,z₂⟩
    have allLive (j : Fin 5) : s j ≠ 0 := by
      induction j using Fin.induction with
      | zero => exact start
      | succ j ih => rw [geom]; exact mul_ne_zero tnz ih
    have model (j : Fin 4) :
        x j.castSucc*s j.castSucc = (0+t⁻¹*x j.castSucc)*s j.succ := by
      rw [zero_add,geom]
      calc
        _ = (t⁻¹*t)*(x j.castSucc*s j.castSucc) := by rw [inv_mul_cancel₀ tnz,one_mul]
        _ = _ := by ring
    obtain ⟨_,_,_,_,ratio⟩ := extend₀ 0 t⁻¹ model (fun j _ => allLive j.succ)
    exact zero_ne_one (α:=K) (by simpa using ratio (mul_inv_cancel₀ tnz))
  · obtain ⟨head,model⟩ := model_of_proportional_head (m:=3) s w a t d μ
      firstClock firstPrimitive proportional
    by_cases zero : d-μ*t = 0
    · have degenerate (k : Fin 4) : (1-μ*((k.val+2 : ℕ) : K))*s k.succ = 0 := by
        have eq := head k
        rw [zero,mul_zero,zero_mul] at eq
        exact eq.symm
      exact five_degenerate_proportional_impossible units (by omega) s t μ
        noThree noPair degenerate minor'
    · let γ := (d-μ*t)⁻¹
      let δ := -μ*γ
      have recurrence : ∀ j : Fin 4, x j.castSucc*s j.castSucc = (γ+δ*x j.castSucc)*s j.succ :=
        model zero
      have live := live_suffix_of_first_three (m:=2) units (by omega) s zero (noThree 0) head
      have fresh (j : Fin 4) (mem : j ∈ S₀) : s j.succ ≠ 0 := by
        have ne := (Finset.mem_erase.mp mem).1
        have v : j.val ≠ 0 := fun eq => ne (Fin.ext eq)
        exact live j.succ (by rw [Fin.val_succ]; omega)
      obtain ⟨inv,Q,degree,fit,ratio⟩ := extend₀ γ δ recurrence fresh
      have dnz : δ ≠ 0 := by intro dz; rw [dz,mul_zero] at inv; exact zero_ne_one inv
      have tδ : t*δ = 1 := five_clock_forced_of_singular units (by omega) s t γ δ
        (inv_ne_zero zero) live recurrence minor'
      have ratioOne : γ/δ = 1 := ratio tδ
      have γeq : γ = δ := by simpa only [one_mul] using (div_eq_iff dnz).mp ratioOne
      have s₂ : s 1 ≠ 0 := by
        intro z
        have eq : (3 : K)*s 1 = (γ+δ*3)*s 2 := recurrence 1
        rw [z,mul_zero,γeq,show δ+δ*3=4*δ by ring] at eq
        exact mul_ne_zero (mul_ne_zero (units 4 (by decide) (by omega)) dnz)
          (live 2 (by decide)) eq.symm
      let P₁ : Fin 2 → K[X] := Fin.cases 1 (fun _ => Q)
      have bounds (i : Fin 2) : (P₁ i).natDegree ≤ 1 := by
        fin_cases i
        · simp [P₁]
        · exact degree.le
      have prev₁ (i : Fin 2) (j : Fin 5) : r i.castSucc j = (P₁ i).eval (x j)*s j := by
        fin_cases i
        · simp [P₁,s]
        · exact fit j
      have allLive (j : Fin 4) (_ : j ∈ Finset.univ) : s j.succ ≠ 0 := by
        by_cases jz : j = 0
        · subst j; exact s₂
        · exact fresh j (Finset.mem_erase.mpr ⟨jz,Finset.mem_univ _⟩)
      obtain ⟨_,_,_,_,_,_,r₂⟩ := polynomial_continuation_of_rows (m:=3) (q:=1)
        units pay s r ind P₁ bounds (tap 1) (y 1) (h 1) t (b 1) γ δ Finset.univ
        (by decide) allLive (fun yz => by simpa [P₁] using zeroClock 1 yz)
        prev₁ (primitive 1) recurrence (clock 1)
      have ratioTwo : γ/δ = 2 := r₂ (Or.inl tδ)
      exact one_ne_zero (α:=K) (by linear_combination ratioOne-ratioTwo)

end RKResearch.Certified.Graded.Chronological
