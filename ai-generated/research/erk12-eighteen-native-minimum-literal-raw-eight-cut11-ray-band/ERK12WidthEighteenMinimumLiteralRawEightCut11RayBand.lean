module
public import ERK12WidthEighteenMinimumLiteralRawEightCut11Ranks

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- An actual step-three row outside L generates the complete
left quotient of the next two primitive flags by its genuine
clock advances. The spans are of original rows, not masks of
a reduced tableau. -/
theorem actual_minimum_literal_raw_eight_cut11_ray_band
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {v : Fin 18→K} (vThree : v∈primitiveBack A b 3) (outside : v∉minimumLiteralAllowedDual A b) :
    let L := minimumLiteralAllowedDual A b
    let Y := diag (reflectedClock A)
    primitiveBack A b 3=L⊔(K ∙ v) ∧
    primitiveBack A b 4=(L⊔(K ∙ v))⊔(K ∙ Y v) ∧
    primitiveBack A b 5=((L⊔(K ∙ v))⊔(K ∙ Y v))⊔(K ∙ Y (Y v)) ∧
    finrank K (primitiveBack A b 5)=6 := by
  let L := minimumLiteralAllowedDual A b
  let Y := diag (reflectedClock A)
  let C := monomialCredit A b
  let P := primitiveBack A b 3
  let W := annih (treeSpace A 6)
  let U := L⊔(K ∙ v)
  let B := U⊔(K ∙ Y v)
  let Z := B⊔(K ∙ Y (Y v))
  have r3 := actual_minimum_literal_raw_eight_outside_primitive_three_rank
    strict ho f6 last axis raw eight vThree outside
  have relative := actual_minimum_literal_raw_eight_step_three_relative_rank strict ho f6 last axis raw
  have supEq : P=L⊔P := Submodule.eq_of_le_of_finrank_le le_sup_right (by
    change finrank K (L ⊔ P : Submodule K (Fin 18→K))≤finrank K P
    change finrank K (L ⊔ P : Submodule K (Fin 18→K))≤4 at relative
    change finrank K P=4 at r3
    omega)
  have lP : L≤P := (le_sup_left : L≤L⊔P).trans supEq.ge
  have lDim : finrank K L=3 :=
    (actual_minimum_literal_raw_eight_allowed_dual_ranks strict ho f6 raw eight).1
  have uDim : finrank K U=4 := by
    change finrank K (L⊔(K ∙ v) : Submodule K (Fin 18→K))=4
    rw [Submodule.finrank_sup_span_singleton outside,lDim]
  have uP : U≤P := sup_le lP ((Submodule.span_singleton_le_iff_mem ..).mpr vThree)
  have eqP : P=U := (Submodule.eq_of_le_of_finrank_le uP (by
    change finrank K P=4 at r3
    omega)).symm
  have wu : U≤W := uP.trans (primitiveBack_annih ho 6 3 (by decide))
  have ls : L.map Y≤L := actual_minimum_literal_raw_allowed_dual_invariant strict ho f6 last axis raw
  have spanMap {x : Fin 18→K} {T : Submodule K (Fin 18→K)} (inT : Y x∈T) :
      (K ∙ x : Submodule K (Fin 18→K)).map Y≤T := by
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hs
    rw [map_smul]
    exact T.smul_mem a inT
  have yOut : Y v∉U := by
    intro inside
    have stable : U.map Y≤U := by
      change (L⊔(K ∙ v) : Submodule K (Fin 18→K)).map Y≤U
      rw [Submodule.map_sup]
      exact sup_le (ls.trans le_sup_left) (spanMap inside)
    have small := actual_minimum_literal_raw_eight_invariant_annihilator_rank_le_three
      strict ho f6 last axis raw eight U wu stable
    omega
  have y4 : Y v∈primitiveBack A b 4 :=
    adjointFlag_clock C 3 (Submodule.mem_map_of_mem vThree)
  have y5 : Y (Y v)∈primitiveBack A b 5 :=
    adjointFlag_clock C 4 (Submodule.mem_map_of_mem y4)
  have b4 : B≤primitiveBack A b 4 := sup_le (uP.trans (adjointFlag_le_succ C 3))
    ((Submodule.span_singleton_le_iff_mem ..).mpr y4)
  have bDim : finrank K B=5 := by
    change finrank K (U⊔(K ∙ Y v) : Submodule K (Fin 18→K))=5
    rw [Submodule.finrank_sup_span_singleton yOut,uDim]
  have p4 := actual_minimum_literal_entire_raw_eight_primitive_rank_five
    strict ho f6 last axis raw eight
  have eq4 : primitiveBack A b 4=B := (Submodule.eq_of_le_of_finrank_le b4 (by omega)).symm
  have bW : B=W := eq4.symm.trans
    (actual_minimum_literal_raw_eight_primitive_four_annihilator strict ho f6 last axis raw eight)
  have yyOut : Y (Y v)∉B := by
    intro inside
    apply actual_minimum_E6_annihilator_not_clock_invariant strict ho f6
    change W.map Y≤W
    rw [←bW]
    change (U⊔(K ∙ Y v) : Submodule K (Fin 18→K)).map Y≤B
    rw [Submodule.map_sup]
    apply sup_le _ (spanMap inside)
    change (L⊔(K ∙ v) : Submodule K (Fin 18→K)).map Y≤B
    rw [Submodule.map_sup]
    exact sup_le ((ls.trans (le_sup_left : L≤U)).trans (le_sup_left : U≤B))
      (spanMap ((le_sup_right : (K ∙ Y v : Submodule K (Fin 18→K))≤B)
        (Submodule.mem_span_singleton_self _)))
  have z5 : Z≤primitiveBack A b 5 := sup_le (b4.trans (adjointFlag_le_succ C 4))
    ((Submodule.span_singleton_le_iff_mem ..).mpr y5)
  have zDim : finrank K Z=6 := by
    change finrank K (B⊔(K ∙ Y (Y v)) : Submodule K (Fin 18→K))=6
    rw [Submodule.finrank_sup_span_singleton yyOut,bDim]
  have cap := actual_minimum_literal_raw_eight_primitive_five_rank_cap strict ho f6 last axis raw eight
  have e5 : primitiveBack A b 5=Z := (Submodule.eq_of_le_of_finrank_le z5 (by omega)).symm
  exact ⟨eqP,eq4,e5,e5.symm ▸ zDim⟩

/-- The entire fifth primitive flag is the exact annihilator of the
original E5 room with just the real last-active coordinate added.
This can be used to certify actual raw-free cardinal columns. -/
theorem actual_minimum_literal_raw_eight_cut11_primitive_five_annihilator
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {v : Fin 18→K} (vThree : v∈primitiveBack A b 3) (outside : v∉minimumLiteralAllowedDual A b) :
    primitiveBack A b 5=annih (treeSpace A 5⊔(K ∙ coordinate (K:=K) t)) := by
  have first := actual_minimum_literal_entire_raw_eight_alignment strict ho f6 last axis raw eight
  rw [annih_sup_coordinate]
  have inside : primitiveBack A b 5≤zeroAt (annih (treeSpace A 5)) t := by
    intro w hw
    exact mem_zeroAt.mpr ⟨primitiveBack_annih ho 5 5 (by decide) hw,
      mem_tailZero.mp (last.primitiveBack_tail strict first 5 hw) t le_rfl⟩
  have abs := actual_minimum_literal_entire_raw_axis_not_in_five strict ho f6 last axis raw
  have debit := finrank_zeroAt_annih (treeSpace A 5) t abs
  have d := finrank_annih (treeSpace A 5)
  rw [Fintype.card_fin] at d
  change WidthTreeRank A 5+finrank K (annih (treeSpace A 5))=18 at d
  rw [(actual_width_eighteen_frame strict ho).numerical5,
    actual_width18_quintic_pure_rank_five strict ho] at d
  have exact5 := (actual_minimum_literal_raw_eight_cut11_ray_band
    strict ho f6 last axis raw eight vThree outside).2.2.2
  exact Submodule.eq_of_le_of_finrank_le inside (by omega)

#print axioms actual_minimum_literal_raw_eight_cut11_ray_band
#print axioms actual_minimum_literal_raw_eight_cut11_primitive_five_annihilator

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
