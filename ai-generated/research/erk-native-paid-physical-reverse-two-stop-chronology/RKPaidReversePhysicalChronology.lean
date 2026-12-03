module

public import RKPaidReversePhysicalPort

import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The two newest distinct-clock stops are on original physical rows.
Repeated clocks after the second stop are killed by its actual mask. -/

namespace RKResearch.Certified.Graded.Reverse.Thin

open RKResearch Module Polynomial RKCert.Endpoint
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] {s p m : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b f : Fin s → K}

theorem paid_reverse_contrast_true_support {Q P : K[X]}
    (qfit : ∀ i, quadraticSeed A b i * f i = Q.eval (reflectedClock A i) * quadraticSeed A b i)
    (pfit : ∀ i, reflectedClock A i * b i * f i = P.eval (reflectedClock A i) * quadraticSeed A b i)
    {i : Fin s} (act : paidReverseContrast A b Q P i ≠ 0) :
    quadraticSeed A b i = 0 ∧ reflectedClock A i ≠ 0 ∧ b i ≠ 0 ∧
      Q.eval (reflectedClock A i) ≠ 0 ∧ f i = 0 := by
  have off : quadraticSeed A b i = 0 := by
    by_contra z
    have he := qfit i
    rw [mul_comm (Q.eval _)] at he
    have e := mul_left_cancel₀ z he
    have ph := pfit i
    rw [e] at ph
    apply act
    simp only [paidReverseContrast, Pi.sub_apply, weightedEval_apply, eval_mul, eval_X]
    change (reflectedClock A i * Q.eval (reflectedClock A i)) * b i -
      P.eval (reflectedClock A i) * quadraticSeed A b i = 0
    linear_combination ph
  have pf := pfit i
  rw [off, mul_zero] at pf
  have wt : reflectedClock A i * Q.eval (reflectedClock A i) * b i ≠ 0 := by
    simpa only [paidReverseContrast, Pi.sub_apply, weightedEval_apply, eval_mul, eval_X,
      off, mul_zero, sub_zero] using act
  obtain ⟨yq, bi⟩ := mul_ne_zero_iff.mp wt
  obtain ⟨y, q⟩ := mul_ne_zero_iff.mp yq
  exact ⟨off, y, bi, q, (mul_eq_zero.mp pf).resolve_left (mul_ne_zero y bi)⟩

/-- Both selected rows and the two original suffix descriptions are
retained; no injectivity or monotonicity of the clock map is required. -/
structure PaidReverseTwoStopData (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K)
    (Q P : K[X]) where
  first : Fin s
  second : Fin s
  prior : second < first
  firstActive : paidReverseContrast A b Q P first ≠ 0
  secondActive : paidReverseContrast A b Q P second ≠ 0
  newClock : reflectedClock A second ≠ reflectedClock A first
  firstSuffix : ∀ k, first < k → paidReverseContrast A b Q P k = 0
  secondSuffix : ∀ k, second < k →
    paidReverseContrast A b Q P k = 0 ∨ reflectedClock A k = reflectedClock A first

/-- Select the newest active row, then the newest active row whose
clock is different. The premise mentions distinct clocks, not weights. -/
theorem exists_paid_reverse_two_stop_data (Q P : K[X])
    (two : ∀ a : K, ∃ i, paidReverseContrast A b Q P i ≠ 0 ∧ reflectedClock A i ≠ a) :
    Nonempty (PaidReverseTwoStopData A b Q P) := by
  classical
  let y := reflectedClock A
  let w := paidReverseContrast A b Q P
  let L := Finset.univ.filter (fun i : Fin s => w i ≠ 0)
  obtain ⟨i, hi, imax⟩ := Finset.exists_max_image L id (by
    obtain ⟨k, kw, _⟩ := two 0
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, kw⟩⟩)
  have iw : w i ≠ 0 := (Finset.mem_filter.mp hi).2
  let M := L.filter (fun k => y k ≠ y i)
  obtain ⟨j, hj, jmax⟩ := Finset.exists_max_image M id (by
    obtain ⟨k, kw, ku⟩ := two (y i)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, kw⟩, ku⟩⟩)
  have jL : j ∈ L := (Finset.mem_filter.mp hj).1
  have jw : w j ≠ 0 := (Finset.mem_filter.mp jL).2
  have jv : y j ≠ y i := (Finset.mem_filter.mp hj).2
  have jlt : j < i := lt_of_le_of_ne (imax j jL) (fun e => jv (congrArg y e))
  refine ⟨⟨i, j, jlt, iw, jw, jv, ?_, ?_⟩⟩
  · intro k hk
    by_contra kn
    exact (not_le_of_gt hk) (imax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, kn⟩))
  · intro k hk
    by_cases kn : w k = 0
    · exact Or.inl kn
    · right
      by_contra ne
      exact (not_le_of_gt hk) (jmax k (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, kn⟩, ne⟩))

/-- First primitive: at the latest active physical row every later
contribution of the contrast is already zero. -/
theorem PaidReverseTwoStopData.first_primitive_paid {Q P : K[X]}
    (D : PaidReverseTwoStopData A b Q P)
    (ha : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) {t : Fin s}
    (y0 : reflectedClock A t = 0) (col : ∀ k, A k t = 0)
    (cover : ∀ w ∈ annih (treeSpace A m), w t = 0 →
      ∀ i, quadraticSeed A b i = 0 → w i = 0)
    (qfit : ∀ i, quadraticSeed A b i * f i = Q.eval (reflectedClock A i) * quadraticSeed A b i)
    (pfit : ∀ i, reflectedClock A i * b i * f i = P.eval (reflectedClock A i) * quadraticSeed A b i)
    (R : K[X]) (qb : m + Q.natDegree + R.natDegree + 3 ≤ p)
    (pb : m + P.natDegree + R.natDegree + 4 ≤ p) :
    (primitive (R * (X * Q))).eval (reflectedClock A D.first) = 0 := by
  obtain ⟨off, _, live, _, _⟩ := paid_reverse_contrast_true_support qfit pfit D.firstActive
  have z : mat A.transpose
      (weightedEval (reflectedClock A) (paidReverseContrast A b Q P) R) D.first = 0 := by
    apply causal_transpose ha
    intro k hk
    simp [D.firstSuffix k (Fin.rev_lt_rev.mp hk)]
  have e := true_port_eval_paid ho y0 col cover Q P R qb pb off
  rw [z] at e
  exact (mul_eq_zero.mp e.symm).resolve_right live

/-- Second primitive: the multiplier X−y(first) kills every surviving
strictly later coordinate, including all physical repetitions. -/
theorem PaidReverseTwoStopData.second_primitive_paid {Q P : K[X]}
    (D : PaidReverseTwoStopData A b Q P)
    (ha : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) {t : Fin s}
    (y0 : reflectedClock A t = 0) (col : ∀ k, A k t = 0)
    (cover : ∀ w ∈ annih (treeSpace A m), w t = 0 →
      ∀ i, quadraticSeed A b i = 0 → w i = 0)
    (qfit : ∀ i, quadraticSeed A b i * f i = Q.eval (reflectedClock A i) * quadraticSeed A b i)
    (pfit : ∀ i, reflectedClock A i * b i * f i = P.eval (reflectedClock A i) * quadraticSeed A b i)
    (R : K[X]) (qb : m + Q.natDegree + R.natDegree + 4 ≤ p)
    (pb : m + P.natDegree + R.natDegree + 5 ≤ p) :
    (primitive ((R * (X - C (reflectedClock A D.first))) * (X * Q))).eval
      (reflectedClock A D.second) = 0 := by
  let H := R * (X - C (reflectedClock A D.first))
  have hd : H.natDegree ≤ R.natDegree + 1 := by
    have e := natDegree_mul_le (p := R) (q := X - C (reflectedClock A D.first))
    rw [natDegree_X_sub_C] at e
    exact e
  obtain ⟨off, _, live, _, _⟩ := paid_reverse_contrast_true_support qfit pfit D.secondActive
  have z : mat A.transpose
      (weightedEval (reflectedClock A) (paidReverseContrast A b Q P) H) D.second = 0 := by
    apply causal_transpose ha
    intro k hk
    rcases D.secondSuffix k (Fin.rev_lt_rev.mp hk) with dead | clock
    · simp [dead]
    · simp [H, clock]
  have e := true_port_eval_paid ho y0 col cover Q P H (by omega) (by omega) off
  rw [z] at e
  exact (mul_eq_zero.mp e.symm).resolve_right live

end
end RKResearch.Certified.Graded.Reverse.Thin
