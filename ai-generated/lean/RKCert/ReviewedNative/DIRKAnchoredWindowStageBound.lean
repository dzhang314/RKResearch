module

public import RKCert.ReviewedNative.DIRKWindowArithmetic
public import RKCert.ReviewedNative.GradedSeparation
public import Mathlib.LinearAlgebra.Matrix.Block

import RKCert.ReviewedNative.DIRKUniform
import RKCert.ReviewedNative.StagePadding
import RKCert.ReviewedNative.Chronological.GradedStep
import RKCert.ReviewedNative.Chronological.LargeBandRank
import RKCert.ReviewedNative.Chronological.ERKTwoJumpConditional
import RKCert.ReviewedNative.ChangeCoefficients
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch

open Module Certified.Graded Certified.Graded.Chronological Certified.StagePadding
open scoped Matrix

universe u

/-- On the original indices, the added zero couplings leave every
monomial stage defect unchanged. -/
private theorem monomialStageDefect_zeroPad_castLE
    {R : Type u} [CommRing R] {s n : ℕ} (A : Matrix (Fin s) (Fin s) R)
    (hn : s ≤ n) (d : ℕ) (i : Fin s) :
    monomialStageDefect (zeroPadMatrix A n) d (Fin.castLE hn i) = monomialStageDefect A d i := by
  have c (l : Fin s) : nodes (zeroPadMatrix A n) (Fin.castLE hn l) = nodes A l :=
    zeroPadMatrix_mulVec_castLE A hn (1 : Fin n → R) l
  have powers : ((nodes (zeroPadMatrix A n))^d) ∘ Fin.castLE hn = (nodes A)^d := by
    funext l
    simp only [Function.comp_apply, Pi.pow_apply, c]
  change ((d+1 : ℕ) : R) * (zeroPadMatrix A n *ᵥ (nodes (zeroPadMatrix A n))^d)
      (Fin.castLE hn i) - nodes (zeroPadMatrix A n) (Fin.castLE hn i) ^ (d+1) =
    ((d+1 : ℕ) : R) * (A *ᵥ (nodes A)^d) i - nodes A i ^ (d+1)
  rw [zeroPadMatrix_mulVec_castLE A hn, powers, c i]

/-- Use the zero row only for clock separation, not as the first retained
row of the chronological compression. -/
private theorem dirk_anchored_weak_window_jump
    {K : Type u} [Field K] {s p j d k : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K} {o : Fin (s+1)}
    (ha : A.IsLowerTriangular) (ho : HasOrder p A b) (dead : ∀ i, A o i = 0)
    (hk : 0 < k) (width : 4*k*k ≤ d+1)
    (primitiveGrade : d ≤ j+1) (momentPay : 2*d ≤ p) (defectPay : j+d ≤ p) :
    finrank K (zeroSpace A j) + k ≤ finrank K (zeroSpace A (j+1)) := by
  have k1 : 1 ≤ k := by omega
  have width4 : 4*1*1 ≤ 4*k*k := Nat.mul_le_mul (Nat.mul_le_mul_left 4 k1) k1
  have weak : WeakCausal (mat A) := by
    intro i v h
    change (A *ᵥ v) i = 0
    rw [lowerTriangular_mulVec_pivot ha i v (fun l hl => h l hl.le), h i le_rfl, mul_zero]
  obtain ⟨P, lower⟩ := zeroSpace_has_weak_residualBand_of_separation weak ho
    primitiveGrade (by omega) (by omega)
    (coeff_defect_separated_zero_row ho dead momentPay (by omega))
  have jump := residualBand_rank_of_weak_width hk width P lower
  have incRank := Submodule.finrank_mono (zeroSpace_mono A (Nat.le_succ j))
  omega

private theorem dirk_anchored_window_late
    {K : Type u} [Field K] {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K} {o : Fin (s+1)}
    (ha : A.IsLowerTriangular) (ho : HasOrder p A b) (dead : ∀ i, A o i = 0)
    (hp : 29 ≤ p) :
    finrank K (zeroSpace A 2) + dirkWindowWeight (p+1) + 14 ≤ s+1 := by
  let J := p-14
  have fmono : Monotone (fun j => finrank K (zeroSpace A j)) :=
    fun _ _ hj => Submodule.finrank_mono (zeroSpace_mono A hj)
  have before := weakWindowWeight_le_rank_cut (p := p+1) (by omega)
    (fun j => finrank K (zeroSpace A j)) fmono
    (fun j k hk grade moment defect => by
      have pos : 0 < 4*k*k := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
      have width : 4*k*k ≤ layerDegree k+1 := by unfold layerDegree; omega
      exact dirk_anchored_weak_window_jump (d := layerDegree k) ha ho dead (by omega)
        width grade (by omega) (by omega))
  change finrank K (zeroSpace A 2) + dirkWindowWeight (p+1) ≤
    finrank K (zeroSpace A J) + 12 at before
  have front := clock_columns_add_zeroSpace_le (q := 14) (j := J) (by dsimp [J]; omega)
    (coeff_defect_separated_zero_row ho dead (by omega) (by dsimp [J]; omega))
  have rev := Reverse.dirk_reverse_rank_budget ha ho (q := J) (n := 12) (by decide)
    (by dsimp [J]; omega)
  omega

private theorem dirk_shifted_window_late
    {K : Type u} [Field K] {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : A.IsLowerTriangular) (ho : HasOrder p A b) (hp : 29 ≤ p) :
    dirkWindowWeight (p+1) + 14 ≤ s+1 := by
  by_cases hq : monomialStageDefect A 1 = 0
  · have dead := dirk_first_row_of_zero_quadratic ha
      (show monomialStageDefect A 1 0 = 0 from congrFun hq 0)
    have count := dirk_anchored_window_late ha ho dead hp
    omega
  · let n := s+2
    have embed : s+1 ≤ n := by dsimp [n]; omega
    let T := zeroPadMatrix A n
    let w := zeroPadVec b n
    have ht : T.IsLowerTriangular := (zeroPadMatrix_lower_iff (A := A) embed).mpr ha
    have hwt : HasOrder p T w := (hasOrder_zeroPad_iff (A := A) (b := b) embed).mpr ho
    have dead (i : Fin n) : T (Fin.last (s+1)) i = 0 :=
      zeroPadMatrix_tail_row A le_rfl
    have qlive : monomialStageDefect T 1 ≠ 0 := by
      intro vanished
      apply hq
      funext i
      simpa only [T, monomialStageDefect_zeroPad_castLE, Pi.zero_apply] using
        congrFun vanished (Fin.castLE embed i)
    have first : 1 ≤ finrank K (zeroSpace T 2) :=
      (dirk_forward_zeroSpace_rank_floor ht hwt (q := 2) (by decide) (by omega)).2 qlive
    have count : finrank K (zeroSpace T 2) + dirkWindowWeight (p+1) + 14 ≤ s+2 :=
      dirk_anchored_window_late (s := s+1) (A := T) (b := w) ht hwt dead hp
    omega

/-- The shifted adjacent-window stage bound over an arbitrary field. -/
theorem HasOrder.dirk_shifted_window_weight_add_fourteen_field
    {K : Type u} [Field K] {s p : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasOrder p A b) (ha : A.IsLowerTriangular) (hp : 28 ≤ p) :
    dirkWindowWeight (p+1) + 14 ≤ s := by
  rcases eq_or_lt_of_le hp with eq | lt
  · subst p
    change dirkWindowWeight 29 + 14 ≤ s
    have prior : 38 ≤ s := ho.dirk_uniform_stages_field ha (by decide)
    simpa only [dirkWindowWeight_twenty_nine] using prior
  · cases s with
    | zero =>
      have prior := ho.dirk_uniform_stages_field ha (by omega)
      omega
    | succ s => exact dirk_shifted_window_late ha ho (by omega)

/-- The same shifted bound over nontrivial commutative rings. The zero
stage is chosen inside the field computation after coefficient transfer. -/
theorem HasOrder.dirk_shifted_window_weight_add_fourteen_ring
    {R : Type u} [CommRing R] [Nontrivial R] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ho : HasOrder p A b) (ha : A.IsLowerTriangular) (hp : 28 ≤ p) :
    dirkWindowWeight (p+1) + 14 ≤ s :=
  ho.lower_triangular_of_all_fields ha
    (fun _ _ _ _ ht h' => h'.dirk_shifted_window_weight_add_fourteen_field ht hp)

end RKResearch
