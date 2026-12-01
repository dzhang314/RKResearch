module
public import ERK12WidthEighteenQuadraticRangeMass
public import ERK12WidthEighteenAlignedPrimitiveFourBand
public import ERK12WidthEighteenMinimumLiteralRawEightNonalignment

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial CardinalPair RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

omit [CharZero K] in
private theorem band_le_full_multiplier (c h : Fin 18→K) (d : ℕ) :
    weightedBand c h d≤(weightedEval c h).range := by
  intro v hv
  obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp hv
  exact ⟨P,rfl⟩

/-- An exact-eight literal entirely raw tableau cannot have a
five-mark quadratic row and its paid four-dimensional h band.
The raw mask is saturated by degree three; on the full multiplier
range all constant mass vanishes by the genuine grade-nine payment.
Subtracting an equal raw read therefore forces the full invariant
multiplier range into the true five-dimensional E6 annihilator. -/
theorem actual_minimum_literal_raw_eight_h_few_of_paid_band
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t)
    (axis : coordinate (K:=K) t∈treeSpace A 6) (raw : zeroSpace A 6≤ghostSpace b)
    (eight : ((physicalZeroSites b).erase 0).card=8)
    (paid : weightedBand (reflectedClock A) (quadraticSeed A b) 4≤annih (treeSpace A 6)) :
    (weightedSites (reflectedClock A) (quadraticSeed A b)).card≤4 := by
  classical
  by_contra! big
  let y := reflectedClock A
  let h := quadraticSeed A b
  let rawH := ghostRestrictRow b h
  let W := annih (treeSpace A 6)
  let H := weightedBand y h 4
  let R := (weightedEval y h).range
  let M := diag (ghostIndicator b)
  have many : 5≤(weightedSites y h).card := by
    change 4<(weightedSites y h).card at big
    omega
  have inc : H≤W := paid
  have total : (physicalZeroSites b).card≤9 := by
    by_cases b0 : b 0=0
    · rw [Finset.card_erase_of_mem (mem_physicalZeroSites.mpr b0)] at eight
      omega
    · rw [Finset.erase_eq_of_notMem (fun e=>b0 (mem_physicalZeroSites.mp e))] at eight
      omega
  have wRank := ghost_inf_masked_annihilator_rank b (treeSpace A 6)
  rw [actual_minimum_literal_axis_raw_origin_free strict ho f6 last axis,
    inf_eq_left.mpr raw,finrank_ghostSpace_eq_card] at wRank
  change WidthPureRank A 6+finrank K (W.map M)=(physicalZeroSites b).card at wRank
  rw [f6] at wRank
  have rawDim : finrank K (W.map M)≤3 := by omega
  have hMask : H.map M=weightedBand y rawH 4 := masked_weightedBand_eq b y h 4
  have hDim := Submodule.finrank_mono (Submodule.map_mono (f:=M) inc)
  rw [hMask,weightedBand_rank_min] at hDim
  have rawSites : (weightedSites y rawH).card≤3 := by
    by_contra! marks
    rw [min_eq_left (by omega : 4≤(weightedSites y rawH).card)] at hDim
    omega
  have maskEq : R.map M=H.map M := by
    calc
      R.map M=(weightedEval y rawH).range := original_weighted_range_raw_mask b y h
      _=weightedBand y rawH 4 := (weightedBand_eq_range _ _ _ (by omega)).symm
      _=H.map M := hMask.symm
  let U := insert (1:K) (originalOffUnitSignedScores A b)
  let V := U.image (fun x=>1-x)
  have grid := actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw
  obtain ⟨ut,_,living⟩ := actual_minimum_literal_axis_entire_raw_clock_support strict ho f6 last axis raw
  have nU : U.card≤7 := by
    have e : U.card≤(originalOffUnitSignedScores A b).card+1 := Finset.card_insert_le _ _
    rw [grid.1] at e
    exact e
  have liveCap : V.card≤7 := Finset.card_image_le.trans nU
  have support : weightedSites y h⊆weightedSites y rawH∪V := by
    intro a ha
    obtain ⟨i,hi,eq⟩ := mem_weightedSites.mp ha
    apply Finset.mem_union.mpr
    by_cases bi : b i=0
    · refine Or.inl (mem_weightedSites.mpr ⟨i,?_,eq⟩)
      simpa [rawH,ghostRestrictRow,bi] using hi
    · have score : nodes A i∈U := by
        apply Finset.mem_insert.mpr
        by_cases isTerm : i=t
        · subst i
          exact Or.inl ut
        · exact Or.inr ((grid.2 _).mpr (by
            simpa [originalLobattoClockD] using (living i isTerm bi).2))
      exact Or.inr (Finset.mem_image.mpr ⟨nodes A i,score,eq⟩)
  have count := (Finset.card_le_card support).trans (Finset.card_union_le _ _)
  have allSites : (weightedSites y h).card≤10 := by omega
  have rawNine : h∈annih (treeSpace A 9) := reflectedStageRow_annih ho 9 1 (by decide)
  have zeroMass := original_reflected_range_constant_mass_zero rawNine allSites
  have late : R≤W := by
    intro v hv
    have masked : M v∈R.map M := Submodule.mem_map_of_mem hv
    rw [maskEq] at masked
    obtain ⟨u,hu,eq⟩ := Submodule.mem_map.mp masked
    have uR : u∈R := band_le_full_multiplier y h 4 hu
    have dz : v-u∈ghostSpace (ghostIndicator b) := by
      apply LinearMap.mem_ker.mpr
      change M (v-u)=0
      rw [map_sub,eq,sub_self]
    have inW := original_reflected_range_living_support_paid ho raw zeroMass (R.sub_mem hv uR) dz
    exact (sub_add_cancel v u) ▸ W.add_mem inW (inc hu)
  have wDim : finrank K W=5 := by
    have eq := finrank_annih (treeSpace A 6)
    rw [Fintype.card_fin] at eq
    change WidthTreeRank A 6+finrank K W=18 at eq
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6] at eq
    omega
  have rDim := Submodule.finrank_mono (band_le_full_multiplier y h 5)
  rw [weightedBand_rank _ _ _ many] at rDim
  change 5≤finrank K R at rDim
  have dimension : finrank K W≤finrank K R := by omega
  have eq : R=W := Submodule.eq_of_le_of_finrank_le late dimension
  apply actual_minimum_E6_annihilator_not_clock_invariant strict ho f6
  change W.map (diag y)≤W
  rw [←eq]
  rintro _ ⟨v,hv,rfl⟩
  exact weighted_range_clock y h hv

/-- The rank-four actual primitive case is impossible in the
original entirely raw literal exact-eight slice. Full rank five
is separate and is not excluded by this multiplier argument. -/
theorem actual_minimum_literal_entire_raw_eight_primitive_rank_five
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t)
    (axis : coordinate (K:=K) t∈treeSpace A 6) (raw : zeroSpace A 6≤ghostSpace b)
    (eight : ((physicalZeroSites b).erase 0).card=8) :
    finrank K (primitiveBack A b 4)=5 := by
  have first := actual_minimum_literal_entire_raw_eight_alignment strict ho f6 last axis raw eight
  have low := back_finrank strict ho 4 (by decide)
  rw [first_dim_zero first,zero_add] at low
  have inc := Submodule.finrank_mono (back_le_primitiveBack (A:=A) (b:=b) 4)
  have cap := Submodule.finrank_mono (primitiveBack_annih ho 6 4 (by decide))
  have dim := finrank_annih (treeSpace A 6)
  rw [Fintype.card_fin] at dim
  change WidthTreeRank A 6+_=_ at dim
  rw [(actual_width_eighteen_frame strict ho).numerical6,f6] at dim
  by_contra different
  have atFour : finrank K (primitiveBack A b 4)=4 := by omega
  obtain ⟨band,many⟩ := actual_aligned_primitive_four_rank_band strict ho first atFour
  have paid : weightedBand (reflectedClock A) (quadraticSeed A b) 4≤annih (treeSpace A 6) := by
    rw [←band 4 (by decide)]
    exact back_annih ho 6 4 (by decide)
  have few := actual_minimum_literal_raw_eight_h_few_of_paid_band strict ho f6 last axis raw eight paid
  omega

#print axioms actual_minimum_literal_raw_eight_h_few_of_paid_band
#print axioms actual_minimum_literal_entire_raw_eight_primitive_rank_five

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
