module
public import ERK12WidthEighteenVisibleQuinticKernel
public import ERK12WidthEighteenRawRankGeneral
public import ERK12WidthEighteenAllRawCensus

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Sharp original visible quintic budget: the full true weighted
space lies in hP3 but vanishes on every actual raw row. Together
with the genuine stable raw kernel, this gives the original
physical bound z ≤ 2k ≤ 8, where k = dim(F5 ∩ ker B). -/
theorem actual_sharp_visible_quintic_ghost_count
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (live : (zeroSpace A 5).map (diag b)≠⊥) :
    (sharpRawHClockSites A b).card+1 ≤ WidthGhostRank A b 5 ∧
      (physicalZeroSites b).card ≤ 2*WidthGhostRank A b 5 ∧ WidthGhostRank A b 5≤4 := by
  let F := zeroSpace A 5
  let L := F.map (diag b)
  let W := annih (treeSpace A 6)
  let m := ghostIndicator b
  let ℓ := (sharpRawHClockSites A b).card
  let k := WidthGhostRank A b 5
  have plus := weighted_image_add_ghost_rank b F
  change finrank K L+k=WidthPureRank A 5 at plus
  have f5 := actual_width18_quintic_pure_rank_five strict ho
  have lp : 0 < finrank K L := by
    by_contra no
    have zero : finrank K L=0 := by omega
    exact live (Submodule.finrank_eq_zero.mp zero)
  obtain ⟨_,band,labels⟩ := actual_sharp_reverse_h_band strict ho f6
  have w4 : finrank K W=4 := by
    change finrank K (annih (treeSpace A 6))=4
    rw [band]
    exact weightedBand_rank _ _ _ ((by decide : 4≤5).trans labels)
  have restriction : finrank K (W.map (diag m))=min 4 ℓ := by
    change finrank K ((annih (treeSpace A 6)).map (diag (ghostIndicator b)))=min 4 ℓ
    rw [band,masked_weightedBand_eq,weightedBand_rank_min]
    change min 4 (weightedSites (reflectedClock A) (sharpMaskedH A b b)).card=min 4 ℓ
    rw [actual_raw_h_sites_eq_masked]
  have into : L≤W ⊓ ghostSpace m := by
    apply le_inf (paid_pure_weighted_image (m:=5) (n:=6) ho (by decide))
    rintro _ ⟨u,_,rfl⟩
    exact diag_b_image_avoids_ghost_mask b u
  have lost := weighted_image_add_ghost_rank m W
  rw [restriction,w4] at lost
  have proj := Submodule.finrank_mono into
  have lb : ℓ≤3 := by
    by_contra big
    rw [min_eq_left (by omega : 4≤ℓ)] at lost
    omega
  rw [min_eq_right (by omega : ℓ≤4)] at lost
  have rawGrow := actual_sharp_visible_quintic_raw_kernel_stable strict ho f6 live
  have mask := actual_sharp_masked_numerical_rank_general strict ho f6 b
  rw [actual_raw_h_sites_eq_masked,finrank_ghostSpace_eq_card] at mask
  change finrank K (ghostSpace b ⊓ treeSpace A 6 : Submodule K (Fin 18 → K))+
      min 4 ℓ=(physicalZeroSites b).card at mask
  rw [min_eq_right (by omega : ℓ≤4)] at mask
  have origin := actual_width18_raw_numerical_origin_debt strict ho
  change _≤finrank K (zeroSpace A 6 ⊓ ghostSpace b : Submodule K (Fin 18 → K))+1 at origin
  rw [rawGrow] at origin
  change _≤k+1 at origin
  change ℓ+1≤k ∧ _≤2*k ∧ k≤4
  omega

theorem actual_sharp_visible_at_most_eight_zeros
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (live : (zeroSpace A 5).map (diag b)≠⊥) :
    (physicalZeroSites b).card≤8 := by
  obtain ⟨_,bound,k⟩ := actual_sharp_visible_quintic_ghost_count strict ho f6 live
  omega

/-- Neither actual sharp branch can have exactly nine physical
zero weights: visible quintic has at most eight, all-raw exactly ten.
The f6=6 profiles are not part of this exclusion. -/
theorem actual_sharp_original_nine_zeros_excluded
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (nine : (physicalZeroSites b).card=9) : False := by
  by_cases live : (zeroSpace A 5).map (diag b)≠⊥
  · have small := actual_sharp_visible_at_most_eight_zeros strict ho f6 live
    omega
  · have zero : (zeroSpace A 5).map (diag b)=⊥ := not_not.mp live
    have allRaw : zeroSpace A 5≤ghostSpace b := by
      intro u hu
      have mem : diag b u∈(zeroSpace A 5).map (diag b) := Submodule.mem_map_of_mem hu
      rw [zero,Submodule.mem_bot] at mem
      exact mem
    have exactTen := (actual_sharp_all_raw_census strict ho f6 allRaw).1
    omega

#print axioms actual_sharp_visible_quintic_ghost_count
#print axioms actual_sharp_visible_at_most_eight_zeros
#print axioms actual_sharp_original_nine_zeros_excluded

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
