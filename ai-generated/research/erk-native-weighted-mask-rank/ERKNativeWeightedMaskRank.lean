module
public import ERKNativeGhostRelativeRank
public import RKCert.ReviewedNative.WeightedClockBand

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open Polynomial Module Reverse RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

def ghostIndicator (a : Fin s → K) : Fin s → K := by
  classical
  exact fun i => if a i=0 then 1 else 0

theorem ghostIndicator_row (a v : Fin s → K) :
    diag (ghostIndicator a) v=ghostRestrictRow a v := by
  classical
  ext i
  by_cases zero : a i=0 <;> simp [diag_apply,ghostIndicator,ghostRestrictRow,zero]

theorem masked_weightedEval_eq (a c h : Fin s → K) (P : K[X]) :
    diag (ghostIndicator a) (weightedEval c h P)=weightedEval c (ghostRestrictRow a h) P := by
  classical
  rw [ghostIndicator_row]
  ext i
  by_cases zero : a i=0 <;> simp [ghostRestrictRow,weightedEval_apply,zero]

theorem masked_weightedBand_eq (a c h : Fin s → K) (k : ℕ) :
    (weightedBand c h k).map (diag (ghostIndicator a))=
      weightedBand c (ghostRestrictRow a h) k := by
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨P,degree,rfl⟩ := mem_weightedBand.mp hw
    exact mem_weightedBand.mpr ⟨P,degree,(masked_weightedEval_eq a c h P).symm⟩
  · intro hv
    obtain ⟨P,degree,rfl⟩ := mem_weightedBand.mp hv
    exact ⟨_,mem_weightedBand.mpr ⟨P,degree,rfl⟩,masked_weightedEval_eq a c h P⟩

/-- The literal weighted Vandermonde rank saturates exactly at the
number of distinct original active labels, even under a mask. -/
theorem weightedBand_rank_min (c h : Fin s → K) (k : ℕ) :
    finrank K (weightedBand c h k)=min k (weightedSites c h).card := by
  by_cases enough : k ≤ (weightedSites c h).card
  · rw [min_eq_left enough,weightedBand_rank _ _ _ enough]
  · have few : (weightedSites c h).card ≤ k := le_of_lt (lt_of_not_ge enough)
    rw [min_eq_right few,weightedBand_eq_range _ _ _ few]
    rw [←weightedBand_eq_range c h (weightedSites c h).card le_rfl]
    exact weightedBand_rank _ _ _ le_rfl

/-- Actual original output images are zero on every physically
zero-weight coordinate, not merely on their pooled clocks. -/
theorem diag_b_image_avoids_ghost_mask (b v : Fin s → K) :
    diag b v ∈ (diag (ghostIndicator b)).ker := by
  classical
  change diag (ghostIndicator b) (diag b v)=0
  ext i
  by_cases raw : b i=0 <;> simp [diag_apply,ghostIndicator,raw]

#print axioms masked_weightedBand_eq
#print axioms weightedBand_rank_min
#print axioms diag_b_image_avoids_ghost_mask

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
