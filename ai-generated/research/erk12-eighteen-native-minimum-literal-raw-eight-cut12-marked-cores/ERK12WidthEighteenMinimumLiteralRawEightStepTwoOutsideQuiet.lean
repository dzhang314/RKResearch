module
public import ERK12WidthEighteenMinimumLiteralRawEightStepThreeRankOne

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- If the original primitive step two has a direction outside
the allowed dual, at least one of any two distinct allowed
clock pools is quiet for every step-three row. This includes
the possibility that the chosen extra direction has no
nonzero allowed block mass at all. No old block is trimmed. -/
theorem actual_minimum_literal_raw_eight_two_pools_some_quiet_of_step_two_outside
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    (outside : ¬primitiveBack A b 2≤minimumLiteralAllowedDual A b) {a x : K} (different : x≠a) :
    (∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b a w=0) ∨
      (∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b x w=0) := by
  classical
  let L := minimumLiteralAllowedDual A b
  let P := primitiveBack A b 3
  let U := L⊔P
  have existsV : ∃ v : Fin 18→K,v∈primitiveBack A b 2 ∧ v∉L := by
    by_contra none
    apply outside
    intro v hv
    by_contra out
    exact none ⟨v,hv,out⟩
  obtain ⟨v,vTwo,vOut⟩ := existsV
  by_cases zero : originalAllowedBlockMass A b a v=0
  · apply Or.inl
    have vThree : v∈P := adjointFlag_le_succ (monomialCredit A b) 2 vTwo
    have ls : L.map (diag (reflectedClock A))≤L :=
      actual_minimum_literal_raw_allowed_dual_invariant strict ho f6 last axis raw
    have ld : finrank K L=3 :=
      (actual_minimum_literal_raw_eight_allowed_dual_ranks strict ho f6 raw eight).1
    have ud : finrank K U≤4 :=
      actual_minimum_literal_raw_eight_step_three_relative_rank strict ho f6 last axis raw
    have shape : L⊔(K ∙ v)=U := by
      apply Submodule.eq_of_le_of_finrank_le
        (sup_le (le_sup_left : L≤U)
          ((Submodule.span_singleton_le_iff_mem ..).mpr ((le_sup_right : P≤U) vThree)))
      rw [Submodule.finrank_sup_span_singleton vOut,ld]
      exact ud
    intro w hw
    have wU : w∈U := (le_sup_right : P≤U) hw
    rw [←shape] at wU
    obtain ⟨l,hl,n,hn,rfl⟩ := Submodule.mem_sup.mp wU
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hn
    rw [original_allowed_block_mass_add,original_allowed_dual_block_mass_zero ls a hl,
      original_allowed_block_mass_smul,zero,mul_zero,add_zero]
  · exact Or.inr (actual_minimum_literal_raw_eight_other_paid_clock_blocks_zero
      strict ho f6 last axis raw eight vTwo zero x different)

#print axioms actual_minimum_literal_raw_eight_two_pools_some_quiet_of_step_two_outside

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
