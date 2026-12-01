module
public import ERK12WidthEighteenMinimumLiteralAxisOriginFree
public import ERK12WidthEighteenMinimumSaturatedRawMask

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem delayed_raw_marks_of_mask_rank_three
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (D : MinimumAlignedDelayed A b t)
    (a : Fin 18→K)
    (rank : finrank K ((annih (treeSpace A 6)).map (diag (ghostIndicator a)))=3) :
    2≤(weightedSites (reflectedClock A) (ghostRestrictRow a (quadraticSeed A b))).card ∧
      (weightedSites (reflectedClock A) (ghostRestrictRow a (quadraticSeed A b))).card≤3 := by
  let W := annih (treeSpace A 6)
  let B := back A b 4
  let I := ghostIndicator a
  have inW : B≤W := back_annih ho 6 4 (by decide)
  have cap := Submodule.finrank_mono (Submodule.map_mono (f:=diag I) inW)
  change finrank K (B.map (diag I))≤finrank K (W.map (diag I)) at cap
  have dimW := finrank_annih (treeSpace A 6)
  rw [Fintype.card_fin] at dimW
  change WidthTreeRank A 6+finrank K W=18 at dimW
  rw [(actual_width_eighteen_frame strict ho).numerical6,f6] at dimW
  have full := weighted_image_add_ghost_rank I W
  change finrank K (W.map (diag I))=3 at rank
  have inKernel : (B⊓ghostSpace I : Submodule K (Fin 18→K))≤W⊓ghostSpace I :=
    inf_le_inf inW le_rfl
  have kernel := Submodule.finrank_mono inKernel
  have count := weighted_image_add_ghost_rank I B
  have four : finrank K B=4 := (D.measured.flagExact 4 (by decide)).1
  have lo : 2≤finrank K (B.map (diag I)) := by omega
  have hi : finrank K (B.map (diag I))≤3 := by omega
  have masked : B.map (diag I)=
      weightedBand (reflectedClock A) (ghostRestrictRow a (quadraticSeed A b)) 4 := by
    change (back A b 4).map (diag (ghostIndicator a))=_
    rw [D.hBand 4 (by decide),masked_weightedBand_eq]
  rw [masked,weightedBand_rank_min] at lo hi
  refine ⟨lo.trans (min_le_right _ _),?_⟩
  by_contra! tooMany
  rw [min_eq_left (by omega : 4≤
    (weightedSites (reflectedClock A) (ghostRestrictRow a (quadraticSeed A b))).card)] at hi
  omega

/-- In the stable seven-zero case, actual alignment forces the
delayed reverse chart. Its quadratic seed has two or three
active raw clock labels, both before and after removing the
literal origin from the physical raw mask. The ranks, mask
sizes and delayed condition are all earned from original order. -/
theorem actual_minimum_aligned_stable_seven_raw_marks
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t)
    (first : firstSeed A b=0)
    (same : (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))=
      zeroSpace A 6⊓ghostSpace b)
    (seven : (physicalZeroSites b).card=7) :
    coordinate (K:=K) t∉treeSpace A 6 ∧ MinimumAlignedDelayed A b t ∧
      (2≤(weightedSites (reflectedClock A) (ghostRestrictRow b (quadraticSeed A b))).card ∧
        (weightedSites (reflectedClock A) (ghostRestrictRow b (quadraticSeed A b))).card≤3) ∧
      (2≤(weightedSites (reflectedClock A) (minimumInternalH A b)).card ∧
        (weightedSites (reflectedClock A) (minimumInternalH A b)).card≤3) := by
  classical
  have absent : coordinate (K:=K) t∉treeSpace A 6 := by
    intro axis
    have cap := actual_minimum_literal_axis_stable_at_most_six_zeros strict ho f6 last axis same
    omega
  have D := actual_minimum_aligned_delayed strict ho f6 last first absent
  obtain ⟨b0,_,maskRank,_,_⟩ :=
    actual_minimum_stable_seven_saturated_origin strict ho f6 same seven
  have k5 := ((actual_minimum_stable_raw_high_census strict ho f6 same).2.2 (by omega)).1
  have atSix : WidthGhostRank A b 6=3 := by
    change finrank K (zeroSpace A 6⊓ghostSpace b : Submodule K (Fin 18→K))=3
    rw [←same]
    exact k5
  let a := minimumInternalMaskWeights b
  have sites : (physicalZeroSites a).card=6 := by
    change (physicalZeroSites (minimumInternalMaskWeights b)).card=6
    rw [minimum_internal_raw_mask_zero_sites,
      Finset.card_erase_of_mem (mem_physicalZeroSites.mpr b0),seven]
  have innerRank : finrank K ((annih (treeSpace A 6)).map (diag (ghostIndicator a)))=3 := by
    have paid := ghost_inf_masked_annihilator_rank a (treeSpace A 6)
    rw [finrank_ghostSpace_eq_card,sites] at paid
    change finrank K (ghostSpace (minimumInternalMaskWeights b)⊓treeSpace A 6 :
      Submodule K (Fin 18→K))+finrank K ((annih (treeSpace A 6)).map (diag (ghostIndicator a)))=6 at paid
    rw [←actual_anchored_raw_six_eq_internal_mask strict ho] at paid
    change WidthGhostRank A b 6+_=_ at paid
    omega
  exact ⟨absent,D,delayed_raw_marks_of_mask_rank_three strict ho f6 D b maskRank,
    delayed_raw_marks_of_mask_rank_three strict ho f6 D a innerRank⟩

#print axioms actual_minimum_aligned_stable_seven_raw_marks

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
