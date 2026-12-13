module

import RKCert.ReviewedNative.Chronological.GradedStep
import RKCert.ReviewedNative.Chronological.DIRKWindowStep
import RKCert.ReviewedNative.ACWordSeparation
import Lean.Elab.Tactic.Omega

open RKResearch RKResearch.Certified.Graded Module
open scoped Matrix

private theorem cast_through_degree {K : Type*} [Field K] {s d : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {U V : Submodule K (Fin (s+1) → K)}
    (weak : Chronological.WeakCausal (mat A)) (inc : U ≤ V)
    (matGrade : U ≤ V.comap (mat A)) (diagGrade : U ≤ V.comap (diag (nodes A)))
    (units : ∀ n : ℕ, 0 < n → n ≤ d → (n : K) ≠ 0)
    (sep : ∀ a : Fin (d+1) → K, coeffEval A d a ∈ U → a = 0)
    (seed : ∀ i : Fin d, monomialStageDefect A i.val ∈ V) :
    ∃ P : Chronological.ResidualBand K d (finrank K V - finrank K U),
      ∀ i j, i < j → P.B i j = 0 :=
  weak_residualBand_of_graded_separation weak inc matGrade diagGrade units sep seed

private theorem word_only_last_row_window_six {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : A.IsLowerTriangular) (h : HasACWordOrder 6 A b)
    (dead : ∀ i, A (Fin.last s) i = 0) :
    (finrank K (acWordZeroSpace A 2) + 1 ≤ finrank K (acWordZeroSpace A 3)) ∧
    (finrank K (acWordZeroSpace A 3) + 1 ≤ finrank K (acWordZeroSpace A 4)) := by
  have step (j : ℕ) (j2 : 2 ≤ j) (j3 : j ≤ 3) :
      finrank K (acWordZeroSpace A j) + 1 ≤ finrank K (acWordZeroSpace A (j+1)) := by
    have units (n : ℕ) (pos : 0 < n) (paid : n ≤ 3) : (n : K) ≠ 0 :=
      (HasQuadratureOrder.isUnit h.hasQuadratureOrder pos (paid.trans (by decide))).ne_zero
    exact dirk_weak_window_jump_of_graded_separation (d := 3) (k := 1) ha
      (U := acWordZeroSpace A j) (V := acWordZeroSpace A (j+1))
      (acWordZeroSpace_mono A (Nat.le_succ j)) (mat_acWordZeroSpace h j (by omega))
      (diag_acWordZeroSpace A j) (by decide) (by decide) units
      (coeff_separated_acWord_zero_row (d := 3) (j := j) h dead (by decide) (by omega))
      (fun i => acWordZeroSpace_mono A (by have hi := i.isLt; omega)
        (monomialStageDefect_mem_acWordZeroSpace A i.val))
  exact ⟨step 2 (by decide) (by decide),step 3 (by decide) (by decide)⟩

#check @weak_residualBand_of_graded_separation
#check @dirk_weak_window_jump_of_graded_separation
#check @cast_through_degree
#check @word_only_last_row_window_six
#print axioms weak_residualBand_of_graded_separation
#print axioms dirk_weak_window_jump_of_graded_separation
#print axioms cast_through_degree
#print axioms word_only_last_row_window_six
