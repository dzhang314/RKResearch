module
public import ERK12WidthEighteenRawNumericalRank
public import ERK12WidthEighteenLivingClockCensus

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- All-raw quintic branch: exactly ten physical zeros, exactly
eight physical living slots with seven distinct original clocks,
and no additional numerical raw-origin degree of freedom. -/
theorem actual_sharp_all_raw_census
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b) :
    (physicalZeroSites b).card=10 ∧
      (physicalLivingSites b).card=8 ∧
      ((physicalLivingSites b).image (reflectedClock A)).card=7 ∧
      sharpRawSextic A b=ghostSpace b ⊓ treeSpace A 6 := by
  classical
  let U := sharpRawSextic A b
  let V := ghostSpace b ⊓ treeSpace A 6
  have uv : U≤V := le_inf inf_le_right (inf_le_left.trans (zeroSpace_le_treeSpace A 6))
  have rankU : finrank K U=6 := by
    change finrank K (sharpRawSextic A b)=6
    rw [actual_sharp_all_raw_sextic_eq_spread strict ho f6 allRaw]
    exact (actual_sharp_spill_spread_frame strict ho f6).1
  have marks : 4≤(weightedSites (reflectedClock A) (sharpMaskedH A b b)).card := by
    rw [actual_raw_h_sites_eq_masked]
    exact (by decide : 4≤5).trans (actual_sharp_all_raw_five_h_clock_sites strict ho f6 allRaw)
  have eqn : finrank K V+4=(physicalZeroSites b).card := by
    rw [←finrank_ghostSpace_eq_card]
    exact actual_sharp_masked_numerical_codim_four strict ho f6 b marks
  have small := actual_sharp_at_most_ten_zero_weights strict ho f6
  have more := Submodule.finrank_mono uv
  have same : U=V := Submodule.eq_of_le_of_finrank_le uv (by omega)
  have total := physical_zero_live_count b
  let S := physicalLivingSites b
  let Y := reflectedClock A
  have many : 7≤(S.image Y).card := actual_sharp_seven_distinct_living_clocks strict ho f6
  obtain ⟨_,i,j,ne,bi,bj,eq⟩ := actual_width18_sharp_requires_spill_and_live_peers strict ho f6
  have drop : (S.image Y).card<S.card := lt_of_le_of_ne Finset.card_image_le (fun same=>by
    apply ne
    exact (Finset.card_image_iff.mp same) (mem_physicalLivingSites.mpr bi)
      (mem_physicalLivingSites.mpr bj) eq)
  change (physicalZeroSites b).card+S.card=18 at total
  exact ⟨by omega,by change S.card=8;omega,by change (S.image Y).card=7;omega,same⟩

#print axioms actual_sharp_all_raw_census

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
