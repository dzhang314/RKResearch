module
public import ERK12WidthEighteenMinimumInternalRawCensus
public import ERK12WidthEighteenLegendreSixModel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- When original physical origin is a ghost, it contributes exactly
one nonpure direction to the original raw numerical sextic. Neither
its own literal axis nor any Gaussian node is assumed. -/
theorem actual_minimum_lost_origin_numerical_rank
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (F : MinimumDelayedVisibleGrowth A b t) (originRaw : b 0=0) :
    finrank K (ghostSpace b⊓treeSpace A 6 : Submodule K (Fin 18→K))=6 := by
  let L := (zeroSpace A 5).map (diag b)
  let M := diag (ghostIndicator b)
  let R := (annih (treeSpace A 6)).map M
  let Z : Submodule K (Fin 18→K) := ghostSpace b⊓treeSpace A 6
  have nine := (actual_minimum_delayed_visible_internal_raw_census strict ho f6 F).1
  have atOrigin : (0:Fin 18)∈physicalZeroSites b := mem_physicalZeroSites.mpr originRaw
  rw [Finset.card_erase_of_mem atOrigin] at nine
  have ten : (physicalZeroSites b).card=10 := by omega
  have mzero : L.map M=⊥ := by
    apply bot_unique
    rintro _ ⟨_,⟨v,_,rfl⟩,rfl⟩
    exact (Submodule.mem_bot K).mpr
      (LinearMap.mem_ker.mp (diag_b_image_avoids_ghost_mask b v))
  have pr : R=weightedBand (reflectedClock A) (ghostRestrictRow b (quadraticSeed A b)) 4 := by
    change (annih (treeSpace A 6)).map (diag (ghostIndicator b))=_
    rw [F.annihSplit,Submodule.map_sup,masked_weightedBand_eq]
    change _⊔L.map M=_
    rw [mzero,sup_bot_eq]
  have bound : finrank K R≤4 := by
    rw [pr,weightedBand_rank_min]
    exact min_le_left _ _
  have acct := ghost_inf_masked_annihilator_rank b (treeSpace A 6)
  change finrank K Z+finrank K R=finrank K (ghostSpace b) at acct
  rw [finrank_ghostSpace_eq_card,ten] at acct
  have upper := actual_width18_raw_numerical_origin_debt strict ho
  change finrank K Z≤WidthGhostRank A b 6+1 at upper
  rw [F.rawSix] at upper
  change finrank K Z=6
  omega

/-- Select and normalize a genuine raw numerical column with literal
origin one, then identify its model by the six ordinary paid moments. -/
theorem actual_minimum_lost_origin_has_legendre_model
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (F : MinimumDelayedVisibleGrowth A b t) (originRaw : b 0=0) :
    ∃ v : Fin 18→K, v∈ghostSpace b ∧ v∈treeSpace A 6 ∧ v 0=1 ∧
      v-evalNodes A (minimumLegendreSix K)∈zeroSpace A 6 := by
  let Z : Submodule K (Fin 18→K) := ghostSpace b⊓treeSpace A 6
  have z : finrank K Z=6 := actual_minimum_lost_origin_numerical_rank strict ho f6 F originRaw
  have nonzero : ∃ u∈Z,u 0≠0 := by
    by_contra none
    have sub : Z≤zeroSpace A 6⊓ghostSpace b := by
      intro v hv
      obtain ⟨raw,paid⟩ := Submodule.mem_inf.mp hv
      have zero : v 0=0 := by
        by_contra no
        exact none ⟨v,hv,no⟩
      exact Submodule.mem_inf.mpr ⟨actual_raw_anchored_E6_is_pure strict ho raw zero paid,raw⟩
    have d := Submodule.finrank_mono sub
    change finrank K Z≤WidthGhostRank A b 6 at d
    rw [z,F.rawSix] at d
    omega
  obtain ⟨u,hu,un⟩ := nonzero
  let v := (u 0)⁻¹ • u
  have vIn : v∈Z := Z.smul_mem _ hu
  obtain ⟨raw,paid⟩ := Submodule.mem_inf.mp vIn
  have origin : v 0=1 := by
    simpa only [v,Pi.smul_apply,smul_eq_mul] using inv_mul_cancel₀ un
  exact ⟨v,raw,paid,origin,actual_raw_origin_legendre_six_model strict ho raw paid origin⟩

#print axioms actual_minimum_lost_origin_numerical_rank
#print axioms actual_minimum_lost_origin_has_legendre_model

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
