module

public import RKCert.ReviewedNative.DIRKWindowArithmetic
public import RKCert.ReviewedNative.GradedSeparation
public import Mathlib.LinearAlgebra.Matrix.Block
public import RKCert.ReviewedNative.ACWordSeparation

import RKCert.ReviewedNative.ACWordDIRKUniform
import RKCert.ReviewedNative.ACWordDIRKWindowStep
import RKCert.ReviewedNative.DIRKOrderSix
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

private theorem dirk_anchored_window_late
    {K : Type u} [Field K] {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K} {o : Fin (s+1)}
    (ha : A.IsLowerTriangular) (h : HasACWordOrder p A b) (dead : ∀ i, A o i = 0)
    (hp : 29 ≤ p) :
    finrank K (acWordZeroSpace A 2) + dirkWindowWeight (p+1) + 14 ≤ s+1 := by
  let J := p-14
  have fmono : Monotone (fun j => finrank K (acWordZeroSpace A j)) :=
    fun _ _ hj => Submodule.finrank_mono (acWordZeroSpace_mono A hj)
  have before := weakWindowWeight_le_rank_cut (p := p+1) (by omega)
    (fun j => finrank K (acWordZeroSpace A j)) fmono
    (fun j k hk grade moment defect => by
      have pos : 0 < 4*k*k := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
      have width : 4*k*k ≤ layerDegree k+1 := by unfold layerDegree; omega
      exact dirk_acWord_anchored_weak_window_jump (j:=j) (d:=layerDegree k) (k:=k) ha h dead
        (by omega) width grade (by omega) (by omega))
  change finrank K (acWordZeroSpace A 2) + dirkWindowWeight (p+1) ≤
    finrank K (acWordZeroSpace A J) + 12 at before
  let H := (coeffEval A 14).range ⊔ acWordZeroSpace A J
  have dimH : finrank K H = 15 + finrank K (acWordZeroSpace A J) :=
    finrank_range_sup_eq_of_separation _ _
      (coeff_separated_acWord_zero_row h dead (d:=14) (j:=J)
        (by omega) (by dsimp [J]; omega))
  have front : finrank K H ≤ finrank K (acWordSpace A J) :=
    Submodule.finrank_mono (acWordMidpoint_le_wordSpace A (q:=14) (j:=J) (by dsimp [J]; omega))
  have rev := Reverse.dirk_acWord_reverse_rank_budget ha h (q := J) (n := 12) (by decide)
    (by dsimp [J]; omega)
  omega

private theorem dirk_shifted_window_late
    {K : Type u} [Field K] {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : A.IsLowerTriangular) (h : HasACWordOrder p A b) (hp : 29 ≤ p) :
    dirkWindowWeight (p+1) + 14 ≤ s+1 := by
  by_cases hq : monomialStageDefect A 1 = 0
  · have dead := dirk_first_row_of_zero_quadratic ha
      (show monomialStageDefect A 1 0 = 0 from congrFun hq 0)
    have count := dirk_anchored_window_late ha h dead hp
    omega
  · let n := s+2
    have embed : s+1 ≤ n := by dsimp [n]; omega
    let T := zeroPadMatrix A n
    let w := zeroPadVec b n
    have ht : T.IsLowerTriangular := (zeroPadMatrix_lower_iff (A := A) embed).mpr ha
    have hwt : HasACWordOrder p T w := (hasACWordOrder_zeroPad_iff (A := A) (b := b) embed).mpr h
    have dead (i : Fin n) : T (Fin.last (s+1)) i = 0 :=
      zeroPadMatrix_tail_row A le_rfl
    have qlive : monomialStageDefect T 1 ≠ 0 := by
      intro vanished
      apply hq
      funext i
      simpa only [T, monomialStageDefect_zeroPad_castLE, Pi.zero_apply] using
        congrFun vanished (Fin.castLE embed i)
    have first : 1 ≤ finrank K (acWordZeroSpace T 2) := by
      by_contra small
      have bot : acWordZeroSpace T 2 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have seed : monomialStageDefect T 1 ∈ acWordZeroSpace T 2 :=
        monomialStageDefect_mem_acWordZeroSpace T 1
      rw [bot, Submodule.mem_bot] at seed
      exact qlive seed
    have count : finrank K (acWordZeroSpace T 2) + dirkWindowWeight (p+1) + 14 ≤ s+2 :=
      dirk_anchored_window_late (s := s+1) (A := T) (b := w) ht hwt dead hp
    omega

namespace Certified.Graded

/-- The shifted adjacent-window stage bound uses only A,C word order. -/
theorem HasACWordOrder.dirk_shifted_window_weight_add_fourteen_field
    {K : Type u} [Field K] {s p : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (h : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 28 ≤ p) :
    dirkWindowWeight (p+1) + 14 ≤ s := by
  rcases eq_or_lt_of_le hp with eq | lt
  · subst p
    change dirkWindowWeight 29 + 14 ≤ s
    have prior : 38 ≤ s := h.dirk_uniform_stages_field ha (by decide)
    simpa only [dirkWindowWeight_twenty_nine] using prior
  · cases s with
    | zero =>
      have prior := h.dirk_uniform_stages_field ha (by omega)
      omega
    | succ s => exact dirk_shifted_window_late ha h (by omega)

/-- Choose the branch and its zero row after reducing the word equations
to a maximal residue field. -/
theorem HasACWordOrder.dirk_shifted_window_weight_add_fourteen_ring
    {R : Type u} [CommRing R] [Nontrivial R] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (h : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 28 ≤ p) :
    dirkWindowWeight (p+1) + 14 ≤ s := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  let _ := hI
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  exact (h.map f).dirk_shifted_window_weight_add_fourteen_field (ha.map f) hp

end Certified.Graded

/-- The shifted adjacent-window stage bound over an arbitrary field. -/
theorem HasOrder.dirk_shifted_window_weight_add_fourteen_field
    {K : Type u} [Field K] {s p : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasOrder p A b) (ha : A.IsLowerTriangular) (hp : 28 ≤ p) :
    dirkWindowWeight (p+1) + 14 ≤ s :=
  HasACWordOrder.dirk_shifted_window_weight_add_fourteen_field (fun t _ ht => ho t ht) ha hp

/-- The same shifted bound over nontrivial commutative rings. The zero
stage is chosen inside the field computation after coefficient transfer. -/
theorem HasOrder.dirk_shifted_window_weight_add_fourteen_ring
    {R : Type u} [CommRing R] [Nontrivial R] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ho : HasOrder p A b) (ha : A.IsLowerTriangular) (hp : 28 ≤ p) :
    dirkWindowWeight (p+1) + 14 ≤ s :=
  HasACWordOrder.dirk_shifted_window_weight_add_fourteen_ring (fun t _ ht => ho t ht) ha hp

end RKResearch
