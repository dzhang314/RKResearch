module

public import RKCert.ReviewedNative.Chronological.GradedStep

import RKCert.ReviewedNative.ReverseFlag
import RKCert.ReviewedNative.Explicit
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Conditional stage count over an arbitrary field

This staging-only lemma separates the paid grade-five base from the
two-jump iteration and terminal reverse count. No repository edits.
-/
namespace RKResearch.Certified.Graded

open RKResearch Module

variable {K : Type*} [Field K] {s p : ℕ}

/-- Count a short clock band in a later space; no claim of equality with
the entire later polynomial-plus-defect decomposition is needed. -/
theorem clock_columns_add_zeroSpace_le {A : Matrix (Fin s) (Fin s) K}
    {q j : ℕ} (qj : q ≤ j)
    (sep : ∀ a, coeffEval A q a ∈ zeroSpace A j → a = 0) :
    q+1 + finrank K (zeroSpace A j) ≤ finrank K (treeSpace A j) := by
  let C := (coeffEval A q).range
  let F := zeroSpace A j
  have dis : C ⊓ F = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    obtain ⟨⟨a, rfl⟩, hf⟩ := Submodule.mem_inf.mp hv
    rw [sep a hf, map_zero]
    exact (⊥ : Submodule K (Fin s → K)).zero_mem
  have hin : Function.Injective (coeffEval A q) :=
    (injective_iff_map_eq_zero _).mpr (fun a z => sep a (z ▸ F.zero_mem))
  have rkC : finrank K C = q+1 := by
    rw [LinearMap.finrank_range_of_inj hin, Module.finrank_fin_fun]
  have rk := Submodule.finrank_sup_add_finrank_inf_eq C F
  rw [dis, finrank_bot, add_zero, rkC] at rk
  rw [← rk]
  apply Submodule.finrank_mono
  apply sup_le _ (zeroSpace_le_treeSpace A j)
  rintro _ ⟨a, rfl⟩
  exact treeSpace_mono A qj (coeffEval_mem_treeSpace A q a)

/-- A grade-five base and the shared two-jump lemma control every
forward defect cut for which the degree-six window is paid. -/
theorem zeroSpace_two_jump_count
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 12 ≤ p)
    (base : 5 ≤ finrank K (zeroSpace A 5))
    {j : ℕ} (j5 : 5 ≤ j) (growthPay : j+5 ≤ p) :
    5+2*(j-5) ≤ finrank K (zeroSpace A j) := by
  have grow (k : ℕ) (hk : 5+k+5 ≤ p) :
      5+2*k ≤ finrank K (zeroSpace A (5+k)) := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      have prev := ih (by omega)
      have step := zeroSpace_two_jump strict ho (j:=5+k) hp (by omega) (by omega)
      have eq : 5+k+1 = 5+(k+1) := by omega
      rw [eq] at step
      omega
  have eq : 5+(j-5) = j := by omega
  have low := grow (j-5) (by rw [eq]; exact growthPay)
  rw [eq] at low
  exact low

/-- Add a paid short clock band to the same forward defect count. The
degree of the clock band need not equal the grade of the cut. -/
theorem treeSpace_two_jump_count
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 12 ≤ p)
    (base : 5 ≤ finrank K (zeroSpace A 5))
    {q j : ℕ} (j5 : 5 ≤ j) (qj : q ≤ j) (growthPay : j+5 ≤ p)
    (momentPay : 2*q ≤ p) (defectPay : j+q ≤ p) :
    q+1+5+2*(j-5) ≤ finrank K (treeSpace A j) := by
  have f := zeroSpace_two_jump_count strict ho hp base j5 growthPay
  have c := clock_columns_add_zeroSpace_le qj
    (explicit_coeff_rectangular strict ho momentPay defectPay)
  omega

/-- A paid grade-five base plus the shared chronological chain gives
the ordinary asymmetrical linear floor over any field. -/
theorem order_two_mul_sub_six_le_stages_of_base
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 12 ≤ p)
    (base : 5 ≤ finrank K (zeroSpace A 5)) :
    2*p-6 ≤ s := by
  cases s with
  | zero =>
    have h := RKResearch.Certified.explicit_order_le_stages strict ho
    omega
  | succ n =>
    have front := treeSpace_two_jump_count strict ho hp base (q:=5) (j:=p-5)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have back := Reverse.backward_count strict ho (p-5) 3 (by omega)
    omega

end RKResearch.Certified.Graded
