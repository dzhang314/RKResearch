module

public import RKCert.ReviewedNative.Chronological.ERKTwoJumpPlusOne
public import RKCert.ReviewedNative.Chronological.LayerArithmetic

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Ordinary order above the paid chronological layers

Only the indicated compressed-band rank assertion is supplied by the
generic matrix argument. The previously verified paid forward base and
backward branch are independent of that assertion.
-/
namespace RKResearch.Certified.Graded

open RKResearch Module Reverse Chronological

variable {K : Type*} [Field K] {s p : ℕ}

/-- The local matrix rank certificate for a specified layer-degree schedule. -/
def LargeBandRankBoundFor (K : Type*) [Field K] (D : ℕ → ℕ) : Prop :=
  ∀ {k g : ℕ}, 3 ≤ k → CompressedBand K (D k) g → k ≤ g

/-- The local matrix rank certificate at the original window degrees. -/
def LargeBandRankBound (K : Type*) [Field K] : Prop :=
  LargeBandRankBoundFor K layerDegree

private theorem originalLayerDegree_large (k : ℕ) (hk : 3 ≤ k) : 8 ≤ layerDegree k :=
  (show 8 ≤ 35 by decide).trans (layerDegree_ge hk)

section NonemptyStages

variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}

/-- The conditional large jump on the full forward defect space. -/
theorem zeroSpace_large_jump_of_band_rank_for {D : ℕ → ℕ}
    (positive : ∀ k, 3 ≤ k → 1 ≤ D k) (bandRank : LargeBandRankBoundFor K D)
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b)
    {j k : ℕ} (active : k ∈ activeLayersFor D p j) :
    finrank K (zeroSpace A j)+k ≤ finrank K (zeroSpace A (j+1)) := by
  obtain ⟨k3, _, prim, mom, defect⟩ := mem_activeLayersFor.mp active
  obtain ⟨P⟩ := zeroSpace_has_compressedBand strict ho (positive k k3) prim mom defect
  have jump := bandRank k3 P
  omega

/-- One cumulative forward count provides the extra dimensions on either cut. -/
theorem lateForwardRankBound_of_large_band_rank_for {D : ℕ → ℕ}
    (large : ∀ k, 3 ≤ k → 8 ≤ D k) (bandRank : LargeBandRankBoundFor K D)
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p)
    (base : 5 ≤ finrank K (zeroSpace A 5)) :
    LateForwardRankBound A p (totalLayerExtraFor D p) := by
  intro q q5 q7
  have extra := layerExtraFor_accumulate (D:=D) (p:=p) (J:=p-q)
    (fun j => finrank K (zeroSpace A j)) (by omega) base
    (fun j j5 late => zeroSpace_two_jump strict ho (by omega) j5 (by omega))
    (fun _ _ _ _ hk => zeroSpace_large_jump_of_band_rank_for (D:=D)
      (fun k hk3 => (show 1 ≤ 8 by decide).trans (large k hk3)) bandRank strict ho hk)
  rw [layerExtraFor_eq_totalLayerExtraFor large (by omega)] at extra
  have clock := clock_columns_add_zeroSpace_le (A:=A) (q:=q) (j:=p-q) (by omega)
    (explicit_coeff_rectangular strict ho (by omega) (by omega))
  omega

/-- The conditional large jump on the full forward defect space. -/
theorem zeroSpace_large_jump_of_band_rank (bandRank : LargeBandRankBound K)
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b)
    {j k : ℕ} (active : k ∈ activeLayers p j) :
    finrank K (zeroSpace A j)+k ≤ finrank K (zeroSpace A (j+1)) :=
  zeroSpace_large_jump_of_band_rank_for (D:=layerDegree)
    (fun k hk => (show 1 ≤ 8 by decide).trans (originalLayerDegree_large k hk))
    bandRank strict ho active

/-- One cumulative forward count provides the extra dimensions on either cut. -/
theorem lateForwardRankBound_of_large_band_rank (bandRank : LargeBandRankBound K)
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p)
    (base : 5 ≤ finrank K (zeroSpace A 5)) :
    LateForwardRankBound A p (totalLayerExtra p) := by
  simpa only [totalLayerExtraFor_layerDegree] using
    lateForwardRankBound_of_large_band_rank_for (D:=layerDegree) originalLayerDegree_large
      bandRank strict ho hp base

end NonemptyStages

/-- Conditional on the generic matrix rank bound, the extra layers survive
both ordinary reverse branches through the last active stage. -/
theorem order_two_mul_sub_five_add_layers_le_stages_for_of_paid {D : ℕ → ℕ}
    (large : ∀ k, 3 ≤ k → 8 ≤ D k) (bandRank : LargeBandRankBoundFor K D)
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p)
    (base : ∀ {n : ℕ} {B : Matrix (Fin (n+1)) (Fin (n+1)) K}
      {w : Fin (n+1) → K}, (∀ i j, i ≤ j → B i j = 0) →
      HasOrder p B w → 5 ≤ finrank K (zeroSpace B 5))
    (d6 : ∀ {n : ℕ} {B : Matrix (Fin (n+1)) (Fin (n+1)) K}
      {w : Fin (n+1) → K}, (∀ i j, i ≤ j → B i j = 0) →
      HasOrder p B w → w (Fin.last n) ≠ 0 → firstSeed B w = 0 →
      ∃ D6 : Submodule K (Fin (n+1) → K),
        6 ≤ finrank K D6 ∧ D6 ≤ annih (treeSpace B (p-7))) :
    2*p-5+totalLayerExtraFor D p ≤ s :=
  order_two_mul_sub_five_add_le_stages_of_late_front strict ho hp
    (fun st ord => lateForwardRankBound_of_large_band_rank_for large bandRank st ord hp (base st ord)) d6

/-- Conditional on the generic matrix rank bound, the extra layers survive
both ordinary reverse branches through the last active stage. -/
theorem order_two_mul_sub_five_add_layers_le_stages_of_paid (bandRank : LargeBandRankBound K)
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p)
    (base : ∀ {n : ℕ} {B : Matrix (Fin (n+1)) (Fin (n+1)) K}
      {w : Fin (n+1) → K}, (∀ i j, i ≤ j → B i j = 0) →
      HasOrder p B w → 5 ≤ finrank K (zeroSpace B 5))
    (d6 : ∀ {n : ℕ} {B : Matrix (Fin (n+1)) (Fin (n+1)) K}
      {w : Fin (n+1) → K}, (∀ i j, i ≤ j → B i j = 0) →
      HasOrder p B w → w (Fin.last n) ≠ 0 → firstSeed B w = 0 →
      ∃ D6 : Submodule K (Fin (n+1) → K),
        6 ≤ finrank K D6 ∧ D6 ≤ annih (treeSpace B (p-7))) :
    2*p-5+totalLayerExtra p ≤ s := by
  simpa only [totalLayerExtraFor_layerDegree] using
    order_two_mul_sub_five_add_layers_le_stages_for_of_paid (D:=layerDegree) originalLayerDegree_large
      bandRank strict ho hp base d6

end RKResearch.Certified.Graded
