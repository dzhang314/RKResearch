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
  exact explicit_origin_coeff_separated (q := q) (j := j) strict ho momentPay defectPay a mem

private theorem paid_fact_ne (units : ∀ n : ℕ, 0 < n → n ≤ p → (n:K) ≠ 0)
    (n : ℕ) (bound : n ≤ p) : (n.factorial : K) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (units _ (Nat.succ_pos _) bound) (ih (by omega))

private def dividedClock (A : Matrix (Fin (s + 1)) (Fin (s + 1)) K) (n : ℕ) :
    Fin (s + 1) → K :=
  (n.factorial : K)⁻¹ • (fun i => nodes A i ^ n)

private theorem inv_fact_cancel (units : ∀ n : ℕ, 0 < n → n ≤ p → (n:K) ≠ 0)
    {n : ℕ} (bound : n+1 ≤ p) :
    ((n+1 : ℕ) : K) * ((n+1).factorial : K)⁻¹ = (n.factorial : K)⁻¹ := by
  have h₁ := units _ (by omega : 0 < n+1) bound
  have hf := paid_fact_ne units n (by omega)
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

private theorem dividedClock_clock (units : ∀ n : ℕ, 0 < n → n ≤ p → (n:K) ≠ 0)
    {n : ℕ} (bound : n+1 ≤ p) :
    ((n+1 : ℕ) : K) • dividedClock A (n+1) =
      diag (nodes A) (dividedClock A n) := by
  ext i
  simp only [dividedClock, Pi.smul_apply, smul_eq_mul, diag_apply, ← mul_assoc]
  rw [inv_fact_cancel units bound, pow_succ]
  ring

private theorem dividedClock_primitive_of_seed
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n:K) ≠ 0)
    {V : Submodule K (Fin (s+1) → K)} {n : ℕ} (bound : n+1 ≤ p)
    (seed : monomialStageDefect A n ∈ V) :
    dividedClock A (n+1) - mat A (dividedClock A n) ∈ V := by
  have e := V.smul_mem (-(((n+1).factorial : K)⁻¹)) seed
  change (-(((n+1).factorial : K)⁻¹)) •
    (((n+1 : ℕ) : K) • mat A (fun i => (nodes A i)^n) -
      (fun i => (nodes A i)^(n+1))) ∈ V at e
  have eq : (-(((n+1).factorial : K)⁻¹)) •
      (((n+1 : ℕ) : K) • mat A (fun i => (nodes A i)^n) - (fun i => (nodes A i)^(n+1))) =
        dividedClock A (n+1) - mat A (dividedClock A n) := by
    funext i
    simp only [dividedClock, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(mat A (fun i => (nodes A i)^n) i) * inv_fact_cancel units bound
  rwa [eq] at e

/-- A separated monomial window stays separated after rescaling its
columns by the inverses of the paid factorials. -/
private theorem dividedClock_combination_separated
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n:K) ≠ 0)
    {U : Submodule K (Fin (s+1) → K)} {d : ℕ} (paid : d ≤ p)
    (sep : ∀ a : Fin (d + 1) → K, coeffEval A d a ∈ U → a = 0)
    (a : Fin (d + 1) → K)
    (hm : Fintype.linearCombination K (fun k : Fin (d + 1) => dividedClock A k.val) a ∈ U) :
    a = 0 := by
  let E (k : Fin (d + 1)) := dividedClock A k.val
  change Fintype.linearCombination K E a ∈ U at hm
  have eq : Fintype.linearCombination K E a =
      coeffEval A d (fun k => a k * (k.val.factorial : K)⁻¹) := by
    rw [coeffEval_apply]
    change (∑ k, a k • E k) = _
    simp only [E, dividedClock, smul_smul, normTree_clockTree]
  rw [eq] at hm
  have z := sep _ hm
  ext k
  exact (mul_eq_zero.mp (congrFun z k)).resolve_right
    (inv_ne_zero (paid_fact_ne units k.val (by have := k.isLt; omega)))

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
  have units : ∀ n : ℕ, 0 < n → n ≤ p → (n:K) ≠ 0 :=
    fun _ hn hp => (ho.natCast_isUnit hn hp).ne_zero
  have sep := dividedClock_combination_separated units (d := d) (U := U) (by omega)
    (explicit_coeff_rectangular strict ho momentPay defectPay)
  exact Chronological.compressedBand_exists U V (zeroSpace_mono A (by omega))
    (fun _ h => origin_zeroSpace strict j h)
    (mat A) (causal_mat strict) (nodes A) E anchor sep (mat_zeroSpace ho j (by omega))
    (diag_zeroSpace A j) (fun k => dividedClock_clock (A:=A) (n:=k.val) units
      (by have := k.isLt; omega))
    (fun k => dividedClock_primitive_of_seed (A:=A) (V:=V) (n:=k.val) units
      (by have := k.isLt; omega)
      (zeroSpace_mono A (by have := k.isLt; omega) (monomialStageDefect_mem A k.val)))

/-- Weak chronology requires only a separated coefficient window, the
two grade maps, and the monomial primitive defects in the upper space. -/
theorem weak_residualBand_of_graded_separation (weak : Chronological.WeakCausal (mat A))
    {U V : Submodule K (Fin (s+1) → K)} {d : ℕ}
    (inc : U ≤ V) (matGrade : U ≤ V.comap (mat A)) (diagGrade : U ≤ V.comap (diag (nodes A)))
    (units : ∀ n : ℕ, 0 < n → n ≤ d → (n:K) ≠ 0)
    (separation : ∀ a : Fin (d+1) → K, coeffEval A d a ∈ U → a = 0)
    (seed : ∀ k : Fin d, monomialStageDefect A k.val ∈ V) :
    ∃ P : Chronological.ResidualBand K d (finrank K V - finrank K U),
      ∀ i j, i < j → P.B i j = 0 := by
  let E (k : Fin (d+1)) := dividedClock A k.val
  have sep := dividedClock_combination_separated (A:=A) (U:=U) (d:=d) units le_rfl separation
  exact Chronological.weak_residualBand_exists U V inc (mat A) weak (nodes A) E sep
    matGrade diagGrade
    (fun k => dividedClock_clock (A:=A) (n:=k.val) units (by have := k.isLt; omega))
    (fun k => dividedClock_primitive_of_seed (A:=A) (V:=V) (n:=k.val) units
      (by have := k.isLt; omega) (seed k))

/-- The weak chronology depends only on a paid separated coefficient
window, regardless of the source of that separation. -/
theorem zeroSpace_has_weak_residualBand_of_separation (weak : Chronological.WeakCausal (mat A))
    (ho : HasOrder p A b) {j d : ℕ} (primitiveGrade : d ≤ j+1)
    (clockPay : d ≤ p) (primitivePay : j+1 ≤ p)
    (separation : ∀ a : Fin (d + 1) → K, coeffEval A d a ∈ zeroSpace A j → a = 0) :
    ∃ P : Chronological.ResidualBand K d
      (finrank K (zeroSpace A (j+1)) - finrank K (zeroSpace A j)),
      ∀ i j, i < j → P.B i j = 0 :=
  weak_residualBand_of_graded_separation weak (U:=zeroSpace A j) (V:=zeroSpace A (j+1)) (d:=d)
    (zeroSpace_mono A (by omega)) (mat_zeroSpace ho j primitivePay) (diag_zeroSpace A j)
    (fun _ hn hp => (ho.natCast_isUnit hn (hp.trans clockPay)).ne_zero) separation
    (fun k => zeroSpace_mono A (by have := k.isLt; omega) (monomialStageDefect_mem A k.val))

/-- For a weakly causal tableau the unanchored quadrature window
pays one more Cauchy moment. The defect grades are unchanged. -/
theorem zeroSpace_has_weak_residualBand (weak : Chronological.WeakCausal (mat A))
    (ho : HasOrder p A b) {j d : ℕ} (primitiveGrade : d ≤ j+1)
    (momentPay : 2*d+1 ≤ p) (defectPay : j+d+1 ≤ p) :
    ∃ P : Chronological.ResidualBand K d
      (finrank K (zeroSpace A (j+1)) - finrank K (zeroSpace A j)),
      ∀ i j, i < j → P.B i j = 0 :=
  zeroSpace_has_weak_residualBand_of_separation weak ho primitiveGrade
    (by omega) (by omega) (coeff_defect_separated_paid ho momentPay (by omega))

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
