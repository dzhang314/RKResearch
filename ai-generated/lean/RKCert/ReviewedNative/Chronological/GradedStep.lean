module

public import RKCert.ReviewedNative.Chronological.JetReduction
public import RKCert.ReviewedNative.GradedSeparation

import RKCert.ReviewedNative.CausalStage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Two new actual homogeneous defect dimensions

Scratch proof draft. The primitive identity uses the normalized native
tree differences and the order's finite unit window, not CharZero.
-/
namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree Module
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin (s + 1)) (Fin (s + 1)) K} {b : Fin (s + 1) → K}

/-- One origin plus q paid moments separates degree q modulo grade j.
The moment and defect budgets are independent. -/
theorem explicit_coeff_rectangular (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder p A b) {q j : ℕ} (momentPay : 2*q ≤ p) (defectPay : j+q ≤ p)
    (a : Fin (q+1) → K) (mem : coeffEval A q a ∈ zeroSpace A j) : a = 0 := by
  have z : coeffEval A q a 0 = 0 := origin_zeroSpace strict j mem
  rw [coeffEval_origin strict] at z
  have ev (i : Fin q) :
      (∑ k : Fin q, a k.succ / ((i.val + k.val + 2 : ℕ) : K)) = 0 := by
    have e : probe A b i.val (coeffEval A q a) = 0 := probe_zeroSpace ho (by have := i.isLt; omega) mem
    rw [probe_coeffEval ho (by have := i.isLt; omega), Fin.sum_univ_succ, z, zero_div, zero_add] at e
    simpa only [Fin.val_succ, Nat.add_assoc] using e
  have rest := moments_detect ho (d:=2) (by decide) (by omega)
    (fun i j => by have := i.isLt; have := j.isLt; omega) (fun k : Fin q => a k.succ) ev
  ext i
  exact Fin.cases z rest i

private theorem paid_fact_ne (ho : HasOrder p A b) (n : ℕ) (bound : n ≤ p) :
    (n.factorial : K) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (ho.natCast_isUnit (Nat.succ_pos _) bound).ne_zero (ih (by omega))

private def dividedClock (A : Matrix (Fin (s + 1)) (Fin (s + 1)) K) (n : ℕ) :
    Fin (s + 1) → K :=
  (n.factorial : K)⁻¹ • (fun i => nodes A i ^ n)

private theorem inv_fact_cancel (ho : HasOrder p A b) {n : ℕ} (bound : n+1 ≤ p) :
    ((n+1 : ℕ) : K) * ((n+1).factorial : K)⁻¹ = (n.factorial : K)⁻¹ := by
  have h₁ := (ho.natCast_isUnit (by omega : 0 < n+1) bound).ne_zero
  have hf := paid_fact_ne ho n (by omega)
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

private theorem dividedClock_clock (ho : HasOrder p A b) {n : ℕ} (bound : n+1 ≤ p) :
    ((n+1 : ℕ) : K) • dividedClock A (n+1) =
      diag (nodes A) (dividedClock A n) := by
  ext i
  simp only [dividedClock, Pi.smul_apply, smul_eq_mul, diag_apply, ← mul_assoc]
  rw [inv_fact_cancel ho bound, pow_succ]
  ring

private theorem dividedClock_primitive (ho : HasOrder p A b) {n : ℕ} (bound : n+1 ≤ p) :
    dividedClock A (n+1) - mat A (dividedClock A n) ∈ zeroSpace A (n+1) := by
  have e := (zeroSpace A (n+1)).smul_mem (-(((n+1).factorial : K)⁻¹))
    (monomialStageDefect_mem A n)
  change (-(((n+1).factorial : K)⁻¹)) •
    (((n+1 : ℕ) : K) • mat A (fun i => (nodes A i)^n) -
      (fun i => (nodes A i)^(n+1))) ∈ zeroSpace A (n+1) at e
  have eq : (-(((n+1).factorial : K)⁻¹)) •
      (((n+1 : ℕ) : K) • mat A (fun i => (nodes A i)^n) - (fun i => (nodes A i)^(n+1))) =
        dividedClock A (n+1) - mat A (dividedClock A n) := by
    funext i
    simp only [dividedClock, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(mat A (fun i => (nodes A i)^n) i) * inv_fact_cancel ho bound
  rwa [eq] at e

/-- Extract a square chronological band from the actual adjacent zero-space
cut. The moment window, defect window, and primitive grade are paid separately. -/
theorem zeroSpace_has_compressedBand (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder p A b) {j d : ℕ} (positive : 1 ≤ d) (primitiveGrade : d ≤ j+1)
    (momentPay : 2*d ≤ p) (defectPay : j+d ≤ p) :
    Nonempty (Chronological.CompressedBand K d
      (finrank K (zeroSpace A (j+1)) - finrank K (zeroSpace A j))) := by
  let U := zeroSpace A j
  let V := zeroSpace A (j+1)
  let E (k : Fin (d+1)) := dividedClock A k.val
  have anchor (k : Fin (d+1)) : E k 0 = if k = 0 then 1 else 0 := by
    have c0 : nodes A 0 = 0 := by
      simp [nodes, Matrix.mulVec, dotProduct, fun l => strict 0 l (Fin.zero_le l)]
    by_cases h : k = 0
    · subst k
      simp [E, dividedClock, c0]
    · have h' : k.val ≠ 0 := fun z => h (Fin.ext z)
      simp [E, dividedClock, c0, h, h']
  have sep (a : Fin (d+1) → K) (hm : Fintype.linearCombination K E a ∈ U) : a = 0 := by
    have eq : Fintype.linearCombination K E a =
        coeffEval A d (fun k => a k * (k.val.factorial : K)⁻¹) := by
      rw [coeffEval_apply]
      change (∑ k, a k • E k) = _
      simp only [E, dividedClock, smul_smul, normTree_clockTree]
    rw [eq] at hm
    have z := explicit_coeff_rectangular strict ho (q:=d) (j:=j) momentPay defectPay _ hm
    ext k
    exact (mul_eq_zero.mp (congrFun z k)).resolve_right
      (inv_ne_zero (paid_fact_ne ho k.val (by have := k.isLt; omega)))
  exact Chronological.compressedBand_exists U V (zeroSpace_mono A (by omega))
    (fun _ h => origin_zeroSpace strict j h)
    (mat A) (causal_mat strict) (nodes A) E anchor sep (mat_zeroSpace ho j (by omega))
    (diag_zeroSpace A j) (fun k => dividedClock_clock ho (by have := k.isLt; omega))
    (fun k => zeroSpace_mono A (by have := k.isLt; omega)
      (dividedClock_primitive ho (by have := k.isLt; omega)))

/-- The full native zero-space increment, not a count on a caterpillar
subspace. p≥12 and j≤p−6 are exactly the ordinary two-jump budgets. -/
theorem zeroSpace_two_jump (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder p A b) {j : ℕ} (p12 : 12 ≤ p) (j5 : 5 ≤ j) (paid : j+6 ≤ p) :
    finrank K (zeroSpace A j) + 2 ≤ finrank K (zeroSpace A (j+1)) := by
  obtain ⟨P⟩ := zeroSpace_has_compressedBand strict ho (d:=6) (j:=j)
    (by decide) (by omega) (by omega) paid
  by_contra h
  have small : finrank K P.W ≤ 1 := P.rank.trans (by omega)
  let Q : Chronological.CompressedBand K 6 1 :=
    ⟨P.h, P.x, P.B, P.W, small, P.first, P.independent, P.strict, P.clockDefect, P.primDefect⟩
  obtain ⟨J⟩ := Q.exists_raw
  exact J.impossible (fun n hp hn => (ho.natCast_isUnit (by omega : 0 < n) (by omega : n ≤ p)).ne_zero)

end
end RKResearch.Certified.Graded
