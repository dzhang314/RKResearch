module
public import ERK12WidthEighteenMinimumInternalRawCensus

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.OneEscape RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The fifth actual h-mark pays grade five, because the literal
reflected clock advects E5 into E6. The extra mark is not an
ordinary reverse method or a further flag saturation claim. -/
theorem actual_minimum_delayed_h_five_marks_paid {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) :
    weightedBand (reflectedClock A) (quadraticSeed A b) 5 ≤ annih (treeSpace A 5) := by
  let y := reflectedClock A
  let h := quadraticSeed A b
  let B := weightedBand y h 4
  have bw : B≤annih (treeSpace A 6) := by
    change weightedBand (reflectedClock A) (quadraticSeed A b) 4 ≤ _
    rw [←D.hBand 4 (by decide),D.measured.backFull]
    exact inf_le_left
  have prev : B≤annih (treeSpace A 5) := bw.trans (annih_antitone (treeSpace_mono A (by decide)))
  have next : B.map (diag y)≤annih (treeSpace A 5) :=
    (Submodule.map_mono bw).trans (annih_map_diag (reflectedClock_treeSpace A 5))
  have same : B⊔B.map (diag y)=weightedBand y h 5 := by
    change weightedBand y h 4⊔(weightedBand y h 4).map (diag y) = weightedBand y h (4+1)
    simp only [weightedBand_eq_actual_clock_chain]
    exact clock_chain_next (T:=diag y) (U:=⊥) (w:=h) (by simp) (by decide)
  change weightedBand y h 5≤annih (treeSpace A 5)
  rw [←same]
  exact sup_le prev next

variable [CharZero K]

/-- In the actual living growing delayed case, the anchored raw
quintic is precisely the kernel of five paid original h-marks on
the nine literal internal raw rows. This is an exact
interpolation constraint before any special scalar score grid. -/
theorem actual_minimum_delayed_raw_quintic_five_mark_kernel
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t) :
    (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))=
      ghostSpace (minimumInternalMaskWeights b)⊓
        annih (weightedBand (reflectedClock A) (minimumInternalH A b) 5) := by
  let a := minimumInternalMaskWeights b
  let y := reflectedClock A
  let h := quadraticSeed A b
  let G := ghostSpace a
  let B := weightedBand y (minimumInternalH A b) 5
  let H : Submodule K (Fin 18→K) := zeroSpace A 5⊓ghostSpace b
  let Z := G⊓annih B
  have maskEq : (weightedBand y h 5).map (diag (ghostIndicator a))=B :=
    masked_weightedBand_eq _ _ _ _
  obtain ⟨nine,six⟩ := actual_minimum_delayed_visible_internal_raw_census strict ho f6 F
  have dG : finrank K G=9 := by
    change finrank K (ghostSpace a)=9
    rw [finrank_ghostSpace_eq_card,show a=minimumInternalMaskWeights b from rfl,
      minimum_internal_raw_mask_zero_sites,nine]
  have dB : finrank K B=5 := weightedBand_rank _ _ _ ((by decide : 5≤6).trans six)
  have bRaw : B≤G := by
    rw [←maskEq]
    rintro _ ⟨u,_,rfl⟩
    exact ghost_axis_mask_image_is_raw a u
  have dim := finrank_ghost_restricted_annihilator bRaw
  change finrank K Z+finrank K B=finrank K G at dim
  have e5 := actual_minimum_delayed_h_five_marks_paid D
  have inc : H≤Z := by
    intro v hv
    obtain ⟨pure,raw⟩ := Submodule.mem_inf.mp hv
    have in6 : v∈(zeroSpace A 6⊓ghostSpace b : Submodule K (Fin 18→K)) :=
      Submodule.mem_inf.mpr ⟨zeroSpace_mono A (by decide) pure,raw⟩
    rw [actual_anchored_raw_six_eq_internal_mask strict ho] at in6
    have internal : v∈G := (Submodule.mem_inf.mp in6).1
    change v∈G⊓annih B
    refine Submodule.mem_inf.mpr ⟨internal,mem_annih.mpr ?_⟩
    intro u uIn
    rw [←maskEq] at uIn
    obtain ⟨w,wh,rfl⟩ := uIn
    rw [←row_diag,ghost_axis_mask_fixes_raw internal,row_apply,dotProduct_comm,←row_apply]
    exact mem_annih.mp (e5 wh) _ (zeroSpace_le_treeSpace A 5 pure)
  have dH : finrank K H=4 := F.rawFive
  change H=Z
  exact Submodule.eq_of_le_of_finrank_le inc (by omega)

#print axioms actual_minimum_delayed_h_five_marks_paid
#print axioms actual_minimum_delayed_raw_quintic_five_mark_kernel

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
