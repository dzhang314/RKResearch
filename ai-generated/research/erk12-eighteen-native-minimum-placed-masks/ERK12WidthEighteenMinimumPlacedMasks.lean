module
public import ERK12WidthEighteenMinimumPhysicalMaskBank
public import ERK12WidthEighteenMinimumExteriorGeometry

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module LiveCore RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

/-- In the true lost-origin two-unit chart, all three literal
mask sources have indices one through four. This earns both
preconditions of the chronological placement from actual reads. -/
theorem actual_minimum_lost_origin_two_unit_masks_early
    (strict : ∀ i k, i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t j : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (P : MinimumProtectedAligned A b t)
    (lost : b 0=0) (earlier : j< t) (bj : b j≠0) (cj : nodes A j=1)
    (peers : minimumLivingUnit A b={t,j})
    {U : Submodule K (Fin 18→ K)} {w : Fin 18→ K} (Head : MinimumLiveHead A 2 U w)
    (split : zeroSpace A 4=U⊔K∙w) (quiet : ∀ u∈U,∀ i,quadraticSeed A b i*u i=0)
    (hasPair : Prop)
    (form : U=scoreSpace K (minimumSilentRawSites A b)⊔
      (if hasPair then K∙minimumUnitPairMask K j t else ⊥))
    (count : (minimumSilentRawSites A b).card+(if hasPair then 1 else 0)=3)
    (readEq : ∀ u∈U,u t=u j) :
    ∃ bank : MinimumThreeMaskBank A U,
      (∀ i,live U i ↔ i∈minimumSilentRawSites A b∨(hasPair∧(i=j∨i=t))) ∧
      (∀ i∈bank.sources,1 ≤ i.val ∧ i.val ≤ 4) := by
  classical
  obtain ⟨bank,covered⟩ := actual_minimum_concrete_uniform_mask_bank strict ho last D P earlier bj cj
    hasPair form count readEq
  have inside : U≤ zeroSpace A 4 := le_sup_left.trans split.ge
  have spanInside : K∙w≤ zeroSpace A 4 := le_sup_right.trans split.ge
  have quartic : w∈zeroSpace A 4 := spanInside (Submodule.mem_span_singleton_self _)
  have rawCore (notPair : ¬hasPair) : U≤ ghostSpace b := by
    rw [form,if_neg notPair,sup_bot_eq]
    exact minimum_silent_raw_score_space_le_ghost
  have inj := actual_minimum_two_unit_exterior_heads_injective strict ho f6 last D F P peers Head
    quartic quiet hasPair rawCore covered
  have zero := actual_minimum_lost_origin_exterior_dormant_zero strict ho f6 last D F lost Head quiet
    (fun i raw => (covered i).mpr (Or.inl raw))
  exact ⟨bank,covered,actual_minimum_three_mask_sources_early strict Head inside bank inj zero⟩

#print axioms actual_minimum_lost_origin_two_unit_masks_early

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
