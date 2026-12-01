module
public import ERK12WidthEighteenMinimumThreeUnitMaskForms
public import ERK12WidthEighteenMinimumThreeMaskPlacementWithUnitClash
public import ERK12WidthEighteenMinimumThreeUnitExterior
public import ERK12WidthEighteenMinimumPhysicalMaskBank

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module LiveCore
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

structure MinimumThreeUnitPlacedMasks (A : Matrix (Fin 18) (Fin 18) ℝ) (b : Fin 18→ℝ)
    (t : Fin 18) (U : Submodule ℝ (Fin 18→ℝ)) where
  peer : Fin 18
  other : Fin 18
  peerBefore : peer < t
  otherBefore : other < t
  distinct : peer≠other
  peers : minimumLivingUnit A b={peer,other,t}
  hasPair : Prop
  form : U=scoreSpace ℝ (minimumSilentRawSites A b)⊔
    (if hasPair then ℝ∙minimumUnitPairMask ℝ peer t else ⊥)
  count : (minimumSilentRawSites A b).card+(if hasPair then 1 else 0)=3
  pairRead : hasPair→∀ v∈zeroSpace A 6,v peer=v t ∧ v other=0
  opposite : hasPair→b peer+b t=0
  bank : MinimumThreeMaskBank A U
  covered : ∀ i,live U i↔i∈minimumSilentRawSites A b∨(hasPair∧(i=peer∨i=t))
  early : ∀ i∈bank.sources, 1 ≤ i.val ∧ i.val ≤ 4

/-- Every surviving original three-unit uniform source is among
physical stages 2–5. Original raw geometry, living pair order,
and the second-head unit clash are all paid, without transporting
ordinary order to a quotient. -/
theorem actual_real_minimum_three_unit_placed_masks
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (P : MinimumProtectedAligned A b t)
    (three : (minimumLivingUnit A b).card=3)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (inside : U≤zeroSpace A 4) (w4 : w∈zeroSpace A 4)
    (quiet : ∀ v∈U,∀ i,quadraticSeed A b i*v i=0) :
    Nonempty (MinimumThreeUnitPlacedMasks A b t U) := by
  classical
  let S := minimumSilentRawSites A b
  let R := scoreSpace ℝ S
  have make (j k : Fin 18) (jt : j < t) (kt : k < t) (jk : j≠k)
      (peers : minimumLivingUnit A b={j,k,t}) (use : Prop)
      (form : U=R⊔(if use then ℝ∙minimumUnitPairMask ℝ j t else ⊥))
      (count : S.card+(if use then 1 else 0)=3)
      (same : use→∀ v∈zeroSpace A 6,v j=v t∧v k=0)
      (opposite : use→b j+b t=0) : Nonempty (MinimumThreeUnitPlacedMasks A b t U) := by
    have jU : j∈minimumLivingUnit A b := by rw [peers]; simp
    obtain ⟨bj,cj⟩ := (minimum_mem_living_unit j).mp jU
    have raw : ¬use→U≤ghostSpace b := by
      intro no
      rw [form,if_neg no,sup_bot_eq]
      exact minimum_silent_raw_score_space_le_ghost
    have reads (v : Fin 18→ℝ) (vU : v∈U) : v t=v j := by
      by_cases yes : use
      · exact (same yes v (zeroSpace_mono A (by decide : 4≤6) (inside vU))).1.symm
      · have b0 := mem_ghostSpace.mp (raw yes vU)
        rw [(mul_eq_zero.mp (b0 t)).resolve_left last.live,(mul_eq_zero.mp (b0 j)).resolve_left bj]
    obtain ⟨bank,cover⟩ := actual_minimum_concrete_uniform_mask_bank strict ho last D P jt bj cj use form count reads
    have wClean : use→w k=0 := fun yes=>(same yes w (zeroSpace_mono A (by decide : 4≤6) w4)).2
    obtain ⟨dup,origin⟩ := actual_minimum_three_unit_exterior_geometry strict ho f6 last D F jt kt jk
      peers Head w4 quiet use raw wClean cover
    have early := actual_minimum_three_masks_early_with_unit_clash strict Head inside bank
      (fun {_ _} i j ix jx iw jw eq ne=>dup
        (by simpa only [P.lastPhysical] using i) (by simpa only [P.lastPhysical] using j) ix jx iw jw eq ne)
      origin
    exact ⟨⟨j,k,jt,kt,jk,peers,use,form,count,same,opposite,bank,cover,early⟩⟩
  rcases actual_real_minimum_three_unit_uniform_forms strict ho f6 last D F three Head quiet with all|pair
  · obtain ⟨p,q,pq,qt,peers⟩ := actual_minimum_three_unit_physical_peers last D three
    exact make p q (pq.trans qt) qt (ne_of_lt pq) peers False (by simpa using all.1)
      (by simpa using all.2) (fun e=>e.elim) (fun e=>e.elim)
  · obtain ⟨j,k,jt,kt,jk,peers,opp,same,form,two⟩ := pair
    exact make j k jt kt jk peers True (by simpa using form) (by simp [S,two]) (fun _=>same) (fun _=>opp)

#print axioms actual_real_minimum_three_unit_placed_masks

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
