module

public import RKCert.ReviewedNative.DIRKWindowArithmetic
public import RKCert.ReviewedNative.GradedSeparation
public import Mathlib.LinearAlgebra.Matrix.Block

import RKCert.ReviewedNative.DIRKUniform
import RKCert.ReviewedNative.Chronological.DIRKWindowStep
import RKCert.ReviewedNative.Chronological.ERKTwoJumpConditional
import RKCert.ReviewedNative.ChangeCoefficients
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded

open RKResearch Module Chronological

universe u

private theorem dirkWindowWeight_late_field
    {K : Type u} [Field K] {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : A.IsLowerTriangular)
    (ho : HasOrder p A b) (hp : 30 ≤ p) :
    dirkWindowWeight p + 16 ≤ s+1 := by
  let J := p-15
  have fmono : Monotone (fun j => finrank K (zeroSpace A j)) :=
    fun _ _ hj => Submodule.finrank_mono (zeroSpace_mono A hj)
  have before := weakWindowWeight_le_rank_cut hp (fun j => finrank K (zeroSpace A j)) fmono
    (fun j k hk grade moment defect => by
      have pos : 0 < 4*k*k := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
      have width : 4*k*k ≤ layerDegree k+1 := by
        unfold layerDegree
        omega
      exact dirk_zeroSpace_weak_window_jump (d := layerDegree k) ha ho (by omega) width
        grade moment defect)
  change finrank K (zeroSpace A 2) + dirkWindowWeight p ≤ finrank K (zeroSpace A J) + 12 at before
  have rev := Reverse.dirk_reverse_rank_budget ha ho (q := J) (n := 13) (by decide)
    (by dsimp [J]; omega)
  by_cases hz : monomialStageDefect A 1 = 0
  · have dead := dirk_first_row_of_zero_quadratic ha
      (show monomialStageDefect A 1 0 = 0 from congrFun hz 0)
    have front := clock_columns_add_zeroSpace_le (q := 15) (j := J) (by dsimp [J]; omega)
      (coeff_defect_separated_zero_row ho dead (by omega) (by dsimp [J]; omega))
    omega
  · have first : 1 ≤ finrank K (zeroSpace A 2) :=
      (dirk_forward_zeroSpace_rank_floor ha ho (q := 2) (by decide) (by omega)).2 hz
    have front := clock_columns_add_zeroSpace_le (q := 14) (j := J) (by dsimp [J]; omega)
      (coeff_defect_separated_paid ho (by omega) (by dsimp [J]; omega))
    omega

end RKResearch.Certified.Graded

namespace RKResearch

open Certified.Graded Certified.Graded.Chronological

universe u

/-- Ordinary lower triangular stage bound over every field. At order 29
the existing uniform floor suffices. -/
theorem HasOrder.dirk_window_weight_add_sixteen_field
    {K : Type u} [Field K] {s p : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasOrder p A b) (ha : A.IsLowerTriangular) (hp : 29 ≤ p) :
    dirkWindowWeight p + 16 ≤ s := by
  rcases eq_or_lt_of_le hp with eq | gt
  · subst p
    have existing : 40 ≤ s := ho.dirk_uniform_stages_field ha (by decide)
    simpa only [dirkWindowWeight_twenty_nine] using existing
  · cases s with
    | zero =>
      have existing := ho.dirk_uniform_stages_field ha (by omega)
      omega
    | succ s => exact Certified.Graded.dirkWindowWeight_late_field ha ho (by omega)

/-- Reduce the tableau to a field first; the quadratic-defect branch need
not survive an arbitrary coefficient map. -/
theorem HasOrder.dirk_window_weight_add_sixteen_ring
    {R : Type u} [CommRing R] [Nontrivial R] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ho : HasOrder p A b) (ha : A.IsLowerTriangular) (hp : 29 ≤ p) :
    dirkWindowWeight p + 16 ≤ s :=
  ho.lower_triangular_of_all_fields ha
    (fun _ _ _ _ ht h' => h'.dirk_window_weight_add_sixteen_field ht hp)

end RKResearch
