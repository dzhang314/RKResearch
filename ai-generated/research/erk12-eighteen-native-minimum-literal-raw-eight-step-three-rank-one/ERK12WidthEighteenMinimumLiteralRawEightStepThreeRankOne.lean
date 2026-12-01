module
public import ERK12WidthEighteenMinimumLiteralRawEightPaidClockBlock

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

theorem original_allowed_block_mass_add
    (x : K) (u v : Fin 18→K) :
    originalAllowedBlockMass A b x (u+v)=originalAllowedBlockMass A b x u+
      originalAllowedBlockMass A b x v := by
  simp only [originalAllowedBlockMass,Pi.add_apply,Finset.sum_add_distrib]

theorem original_allowed_block_mass_smul
    (x c : K) (u : Fin 18→K) :
    originalAllowedBlockMass A b x (c • u)=c*originalAllowedBlockMass A b x u := by
  simp only [originalAllowedBlockMass,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

variable [CharZero K]

/-- The original step-three flag gains at most one dimension
modulo L. This does not assert that its sum with L is invariant:
only if it were all of W would the paid next clock imply
invariance of W, contrary to the independent reverse gain. -/
theorem actual_minimum_literal_raw_eight_step_three_relative_rank
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) :
    finrank K (minimumLiteralAllowedDual A b⊔primitiveBack A b 3 : Submodule K (Fin 18→K))≤4 := by
  let L := minimumLiteralAllowedDual A b
  let U := L⊔primitiveBack A b 3
  let W := annih (treeSpace A 6)
  let Y := diag (reflectedClock A)
  have lw : L≤W := inf_le_left
  have pw : primitiveBack A b 3≤W := primitiveBack_annih ho 6 3 (by decide)
  have uw : U≤W := sup_le lw pw
  have ls : L.map Y≤L := actual_minimum_literal_raw_allowed_dual_invariant strict ho f6 last axis raw
  have clockPayment : U.map Y≤W := by
    change (L⊔primitiveBack A b 3 : Submodule K (Fin 18→K)).map Y≤W
    rw [Submodule.map_sup]
    exact sup_le (ls.trans lw) ((adjointFlag_clock (monomialCredit A b) 3).trans
      (primitiveBack_annih ho 6 4 (by decide)))
  have notAll : U≠W := by
    intro eq
    rw [eq] at clockPayment
    exact (actual_minimum_E6_annihilator_not_clock_invariant strict ho f6) clockPayment
  have wd : finrank K W=5 := by
    have d := finrank_annih (treeSpace A 6)
    rw [Fintype.card_fin] at d
    change WidthTreeRank A 6+finrank K W=18 at d
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6] at d
    omega
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne uw notAll)
  change finrank K U≤4
  omega

/-- A nonzero actual allowed block read of a step-three row
pivots every other step-three allowed mass. The rank-one
identity does not treat this quotient as clock-invariant. -/
theorem actual_minimum_literal_raw_eight_step_three_mass_rank_one
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {v w : Fin 18→K} (vPaid : v∈primitiveBack A b 3) (wPaid : w∈primitiveBack A b 3)
    {a : K} (pivot : originalAllowedBlockMass A b a v≠0) (x : K) :
    originalAllowedBlockMass A b a v*originalAllowedBlockMass A b x w=
      originalAllowedBlockMass A b x v*originalAllowedBlockMass A b a w := by
  let L := minimumLiteralAllowedDual A b
  let P := primitiveBack A b 3
  let U := L⊔P
  have ls : L.map (diag (reflectedClock A))≤L :=
    actual_minimum_literal_raw_allowed_dual_invariant strict ho f6 last axis raw
  have ld : finrank K L=3 :=
    (actual_minimum_literal_raw_eight_allowed_dual_ranks strict ho f6 raw eight).1
  have ud : finrank K U≤4 :=
    actual_minimum_literal_raw_eight_step_three_relative_rank strict ho f6 last axis raw
  have vOut : v∉L := fun inL=>pivot (original_allowed_dual_block_mass_zero ls a inL)
  have small : L⊔(K ∙ v)≤U :=
    sup_le (le_sup_left : L≤U)
      ((Submodule.span_singleton_le_iff_mem ..).mpr ((le_sup_right : P≤U) vPaid))
  have shape : L⊔(K ∙ v)=U := by
    apply Submodule.eq_of_le_of_finrank_le small
    rw [Submodule.finrank_sup_span_singleton vOut,ld]
    exact ud
  have wU : w∈U := (le_sup_right : P≤U) wPaid
  rw [←shape] at wU
  obtain ⟨u,hu,n,hn,rfl⟩ := Submodule.mem_sup.mp wU
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hn
  rw [original_allowed_block_mass_add,original_allowed_block_mass_add,
    original_allowed_dual_block_mass_zero ls x hu,original_allowed_dual_block_mass_zero ls a hu,
    zero_add,zero_add,original_allowed_block_mass_smul,original_allowed_block_mass_smul]
  ac_rfl

#print axioms actual_minimum_literal_raw_eight_step_three_relative_rank
#print axioms actual_minimum_literal_raw_eight_step_three_mass_rank_one

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
