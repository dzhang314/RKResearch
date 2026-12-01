module
public import ERK12WidthEighteenMinimumLiteralRawEightCut11FreshGeometry
public import ERK12WidthEighteenMinimumLiteralRawEightStepTwoContained

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- At least one actual fresh cut-11 block earns a step-three
mass outside the allowed dual. This is not a step-two mark:
those have been independently excluded. -/
theorem actual_minimum_literal_raw_eight_cut11_step_three_outside
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=11) :
    ∃ v : Fin 18→K,v∈primitiveBack A b 3 ∧ v∉minimumLiteralAllowedDual A b := by
  classical
  let L := minimumLiteralAllowedDual A b
  by_contra none
  have inc : primitiveBack A b 3≤L := by
    intro v hv
    by_contra bad
    exact none ⟨v,hv,bad⟩
  have ls : L.map (diag (reflectedClock A))≤L :=
    actual_minimum_literal_raw_allowed_dual_invariant strict ho f6 last axis raw
  have quiet (x : K) : ∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b x w=0 :=
    fun _ hw=>original_allowed_dual_block_mass_zero ls x (inc hw)
  obtain ⟨T,dim,pay⟩ :=
    actual_minimum_literal_raw_eight_cut11_fresh_scores strict ho f6 last axis raw E cut
  have yes : 0<T.card := by rw [dim]; decide
  obtain ⟨x,xT⟩ := Finset.card_pos.mp yes
  have another : 0<(T.erase x).card := by rw [Finset.card_erase_of_mem xT,dim]; decide
  obtain ⟨z,zE⟩ := Finset.card_pos.mp another
  obtain ⟨zx,zT⟩ := Finset.mem_erase.mp zE
  obtain ⟨xOff,xB,_,xTail⟩ := pay x xT
  obtain ⟨zOff,zB,_,zTail⟩ := pay z zT
  exact actual_minimum_literal_raw_eight_cut11_two_fresh_not_both_quiet
    strict ho f6 last axis raw eight E cut zx.symm xOff zOff xB zB xTail zTail (quiet x) (quiet z)

/-- The genuine step-three relative ray and the original step-two
rank force total step-three rank four. A rank-three flag would
identify its allowed intersection with step two, forcing that
step to be invariant and to gain two, not one. -/
theorem actual_minimum_literal_raw_eight_outside_primitive_three_rank
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {v : Fin 18→K} (vThree : v∈primitiveBack A b 3) (outside : v∉minimumLiteralAllowedDual A b) :
    finrank K (primitiveBack A b 3)=4 := by
  let P := primitiveBack A b 3
  let L := minimumLiteralAllowedDual A b
  let I := P⊓L
  let Y := diag (reflectedClock A)
  let C := monomialCredit A b
  have cap := actual_minimum_literal_raw_eight_step_three_relative_rank strict ho f6 last axis raw
  have cp : finrank K P≤4 :=
    (Submodule.finrank_mono (le_sup_right : P≤L⊔P)).trans cap
  have inc := actual_minimum_literal_raw_eight_step_two_contained strict ho f6 last axis raw eight
  have two := actual_minimum_literal_raw_eight_primitive_two_rank strict ho f6 last axis raw eight
  have twoI : primitiveBack A b 2≤I := le_inf (adjointFlag_le_succ C 2) inc
  by_contra different
  have small : finrank K P≤3 := by
    change ¬finrank K P=4 at different
    omega
  have notall : I≠P := by
    intro e
    have w : v∈I := e.symm ▸ vThree
    exact outside (Submodule.mem_inf.mp w).2
  have il : finrank K I<finrank K P :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (inf_le_left : I≤P) notall)
  have equal : primitiveBack A b 2=I := Submodule.eq_of_le_of_finrank_le twoI (by omega)
  have Lstable : L.map Y≤L :=
    actual_minimum_literal_raw_allowed_dual_invariant strict ho f6 last axis raw
  have stable : (primitiveBack A b 2).map Y≤primitiveBack A b 2 := by
    rintro _ ⟨w,hw,rfl⟩
    have wI : Y w∈I := Submodule.mem_inf.mpr
      ⟨adjointFlag_clock C 2 (Submodule.mem_map_of_mem hw),
        Lstable (Submodule.mem_map_of_mem (inc hw))⟩
    exact equal.symm ▸ wI
  have gain := reverse_clock_invariant_gain strict ho 2 (by decide) stable
  change finrank K (primitiveBack A b 2)+2≤finrank K P at gain
  omega

/-- The genuine cut-11 primitive step three is the entire E7
annihilator. Grade seven is clock-tight without assuming any
degree-seven scalar separation. -/
theorem actual_minimum_literal_raw_eight_cut11_grade_seven
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=11) :
    WidthTreeRank A 7=14 ∧ primitiveBack A b 3=annih (treeSpace A 7) ∧
      treeSpace A 7=treeSpace A 6⊔(treeSpace A 6).map (diag (reflectedClock A)) := by
  obtain ⟨v,vThree,outside⟩ :=
    actual_minimum_literal_raw_eight_cut11_step_three_outside strict ho f6 last axis raw eight E cut
  have p := actual_minimum_literal_raw_eight_outside_primitive_three_rank
    strict ho f6 last axis raw eight vThree outside
  have d7 := finrank_annih (treeSpace A 7)
  rw [Fintype.card_fin] at d7
  change WidthTreeRank A 7+finrank K (annih (treeSpace A 7))=18 at d7
  have leak : ¬(treeSpace A 6).map (diag (reflectedClock A))≤treeSpace A 6 := by
    intro stable
    exact actual_minimum_E6_annihilator_not_clock_invariant strict ho f6
      (annih_map_diag (Submodule.map_le_iff_le_comap.mp stable))
  let D := treeSpace A 6⊔(treeSpace A 6).map (diag (reflectedClock A))
  have up : D≤treeSpace A 7 := sup_le (treeSpace_mono A (by decide))
    (Submodule.map_le_iff_le_comap.mpr (reflectedClock_treeSpace A 6))
  have grow : treeSpace A 6<D := by
    apply lt_of_le_of_ne (le_sup_left : treeSpace A 6≤D)
    intro eq
    exact leak ((show (treeSpace A 6).map (diag (reflectedClock A))≤D from le_sup_right).trans eq.ge)
  have lower : WidthTreeRank A 6<finrank K D := Submodule.finrank_lt_finrank_of_lt grow
  have d6 : WidthTreeRank A 6=13 := by rw [(actual_width_eighteen_frame strict ho).numerical6,f6]
  have inc : primitiveBack A b 3≤annih (treeSpace A 7) := primitiveBack_annih ho 7 3 (by decide)
  have r := Submodule.finrank_mono inc
  have cap := Submodule.finrank_mono up
  change finrank K D≤WidthTreeRank A 7 at cap
  exact ⟨by omega,Submodule.eq_of_le_of_finrank_le inc (by omega),
    (Submodule.eq_of_le_of_finrank_le up (by
      change WidthTreeRank A 7 ≤ finrank K D
      omega)).symm⟩

#print axioms actual_minimum_literal_raw_eight_cut11_step_three_outside
#print axioms actual_minimum_literal_raw_eight_outside_primitive_three_rank
#print axioms actual_minimum_literal_raw_eight_cut11_grade_seven

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
