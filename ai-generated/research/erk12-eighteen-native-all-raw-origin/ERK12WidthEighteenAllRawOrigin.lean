module
public import ERK12WidthEighteenAllRawCensus

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The mask comparison only suppresses original physical
stage 1. It does not replace b, h, or the order on identification. -/
theorem actual_sharp_all_raw_origin_living
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b) :
    b 0≠0 := by
  classical
  intro origRaw
  let a : Fin 18→K := fun i=>if i=0 then 1 else b i
  let Y := reflectedClock A
  let S := weightedSites Y (sharpMaskedH A b a)
  let T := weightedSites Y (sharpMaskedH A b b)
  have many : 5≤T.card := by
    change 5≤(weightedSites Y (sharpMaskedH A b b)).card
    rw [actual_raw_h_sites_eq_masked]
    exact actual_sharp_all_raw_five_h_clock_sites strict ho f6 allRaw
  have includeMarks : T⊆insert (Y 0) S := by
    intro z mem
    obtain ⟨i,active,clock⟩ := mem_weightedSites.mp mem
    by_cases atOrigin : i=0
    · subst i
      rw [←clock]
      exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (mem_weightedSites.mpr ⟨i,?_,clock⟩)
      simpa only [a,sharpMaskedH,ghostRestrictRow,if_neg atOrigin] using active
  have fewLoss := (Finset.card_le_card includeMarks).trans (Finset.card_insert_le (Y 0) S)
  have marks : 4≤S.card := by omega
  have countMask : physicalZeroSites a=(physicalZeroSites b).erase 0 := by
    ext i
    by_cases origin : i=0
    · simp [a,origin]
    · simp [a,origin]
  have size : (physicalZeroSites a).card=9 := by
    have z := (actual_sharp_all_raw_census strict ho f6 allRaw).1
    rw [countMask,Finset.card_erase_of_mem (mem_physicalZeroSites.mpr origRaw),z]
  have count := actual_sharp_masked_numerical_codim_four strict ho f6 a marks
  rw [finrank_ghostSpace_eq_card,size] at count
  have eq : sharpRawSextic A b=ghostSpace a ⊓ treeSpace A 6 := by
    ext v
    simp only [sharpRawSextic,Submodule.mem_inf]
    constructor
    · rintro ⟨pure,raw⟩
      refine ⟨mem_ghostSpace.mpr (fun i=>?_ ),zeroSpace_le_treeSpace A 6 pure⟩
      by_cases origin : i=0
      · subst i
        have z : v 0=0 := origin_zeroSpace strict 6 pure
        rw [z,mul_zero]
      · simpa only [a,if_neg origin] using mem_ghostSpace.mp raw i
    · rintro ⟨masked,through⟩
      have originRead : v 0=0 := by
        simpa only [a,if_pos rfl,one_mul] using mem_ghostSpace.mp masked 0
      have raw : v∈ghostSpace b := mem_ghostSpace.mpr (fun i=>by
        by_cases e : i=0
        · rw [e,originRead,mul_zero]
        · simpa only [a,if_neg e] using mem_ghostSpace.mp masked i)
      exact ⟨actual_raw_anchored_E6_is_pure strict ho raw originRead through,raw⟩
  rw [←eq,actual_sharp_all_raw_sextic_eq_spread strict ho f6 allRaw,
    (actual_sharp_spill_spread_frame strict ho f6).1] at count
  omega

#print axioms actual_sharp_all_raw_origin_living

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
