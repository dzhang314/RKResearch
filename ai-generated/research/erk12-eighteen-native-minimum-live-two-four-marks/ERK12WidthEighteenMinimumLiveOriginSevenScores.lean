module
public import ERK12WidthEighteenMinimumLivingCensus
public import ERK12WidthEighteenMinimumExteriorGeometry

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module LiveCore RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

theorem minimum_strict_origin_clock_zero (strict : ∀ i k,i ≤ k → A i k=0) :
    nodes A 0=0 := by
  have zero (i : Fin 18) : A 0 i=0 := strict 0 i (Fin.zero_le _)
  simp [nodes,Matrix.mulVec,dotProduct,zero]

theorem minimum_mem_living_off_unit (i : Fin 18) :
    i∈minimumLivingOffUnit A b ↔ b i≠0 ∧ nodes A i≠1 := by
  simp [minimumLivingOffUnit,mem_physicalLivingSites]

theorem minimum_mem_living_unit (i : Fin 18) :
    i∈minimumLivingUnit A b ↔ b i≠0 ∧ nodes A i=1 := by
  simp [minimumLivingUnit,mem_physicalLivingSites]

/-- With living origin and two actual unit peers, seven genuine
off-unit physical scores remain, with a unique original zero. -/
theorem actual_minimum_live_origin_has_seven_scores
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (origin : b 0≠0) (two : (minimumLivingUnit A b).card=2) :
    let S := minimumLivingOffUnit A b
    S.card=7 ∧ (0:Fin 18)∈S ∧ Set.InjOn (nodes A) S ∧ Set.InjOn (reflectedClock A) S := by
  dsimp only
  obtain ⟨inj,all⟩ := actual_minimum_delayed_visible_living_census strict ho f6 last D F
  have seven : (minimumLivingOffUnit A b).card=7 := by
    rcases all with ⟨lost,_,_⟩|⟨_,alt⟩
    · exact (origin lost).elim
    · rcases alt with small|large
      · omega
      · exact large.1
  have zero : nodes A 0≠1 := by rw [minimum_strict_origin_clock_zero strict]; exact zero_ne_one
  refine ⟨seven,(minimum_mem_living_off_unit 0).mpr ⟨origin,zero⟩,inj,?_⟩
  intro i hi j hj eq
  apply inj hi hj
  change (1:K)-nodes A i=1-nodes A j at eq
  calc
    nodes A i = 1-(1-nodes A i) := (sub_sub_cancel _ _).symm
    _ = 1-(1-nodes A j) := by rw [eq]
    _ = nodes A j := sub_sub_cancel _ _

/-- Exterior dormant clock zero is physical origin when the
physical origin lives. This uses only living off-unit injectivity,
not the fixed lost-origin Gaussian grid. -/
theorem actual_minimum_live_origin_exterior_dormant_zero
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (origin : b 0≠0)
    {U : Submodule K (Fin 18→ K)} {w : Fin 18→ K} (Head : MinimumLiveHead A 2 U w)
    (quiet : ∀ u∈U,∀ i,quadraticSeed A b i*u i=0)
    (covered : ∀ i∈minimumSilentRawSites A b,live U i)
    (i : Fin 18) (outside : ¬live U i) (dormant : w i=0) (clock : nodes A i=0) : i=0 := by
  by_cases raw : b i=0
  · have ne : i≠0 := fun e=>origin (by rwa [e] at raw)
    have active : quadraticSeed A b i≠0 := by
      intro zero
      exact outside (covered i ((mem_minimumSilentRawSites i).mpr ⟨ne,raw,zero⟩))
    exact (actual_minimum_head_nonzero_on_internal_raw_active strict ho f6 F Head quiet
      (minimum_internal_h_of_actual_raw ne raw active) dormant).elim
  · have o := minimum_strict_origin_clock_zero strict
    exact minimum_delayed_distinct_living_off_unit ho D F raw origin
      (by rw [clock]; exact zero_ne_one) (clock.trans o.symm)

#print axioms actual_minimum_live_origin_has_seven_scores
#print axioms actual_minimum_live_origin_exterior_dormant_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
