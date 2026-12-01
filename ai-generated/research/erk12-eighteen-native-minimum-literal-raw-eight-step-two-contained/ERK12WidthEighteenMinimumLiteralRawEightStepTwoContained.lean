module
public import ERK12WidthEighteenMinimumLiteralRawEightInvariantPlane
public import ERK12WidthEighteenMinimumLiteralRawEightStepThreeRankOne
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Every actual primitive step-two row belongs to the original
allowed dual in the literal exact-eight entirely raw chart.
A hypothetical outside row and its two paid clock advances
would produce a stable four-plane in the actual E6 annihilator,
also when that row has no visible allowed block mass. -/
theorem actual_minimum_literal_raw_eight_step_two_contained
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8) :
    primitiveBack A b 2≤minimumLiteralAllowedDual A b := by
  let W := annih (treeSpace A 6)
  let L := minimumLiteralAllowedDual A b
  let Y := diag (reflectedClock A)
  let D := W⊓W.comap Y
  let C := monomialCredit A b
  have lw : L≤W := inf_le_left
  have ls : L.map Y≤L :=
    actual_minimum_literal_raw_allowed_dual_invariant strict ho f6 last axis raw
  have ld : finrank K L=3 :=
    (actual_minimum_literal_raw_eight_allowed_dual_ranks strict ho f6 raw eight).1
  have wd : finrank K W=5 := by
    have eq := finrank_annih (treeSpace A 6)
    rw [Fintype.card_fin] at eq
    change WidthTreeRank A 6+finrank K W=18 at eq
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6] at eq
    omega
  have notall : D≠W := by
    intro eq
    apply actual_minimum_E6_annihilator_not_clock_invariant strict ho f6
    rintro _ ⟨w,hw,rfl⟩
    have inD : w∈D := eq.symm ▸ hw
    exact (Submodule.mem_inf.mp inD).2
  have capD : finrank K D≤4 := by
    have lt : finrank K D < finrank K W :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (inf_le_left : D≤W) notall)
    omega
  have lD : L≤D := le_inf lw (Submodule.map_le_iff_le_comap.mp (ls.trans lw))
  intro v v2
  by_contra vL
  let U := L⊔(K ∙ v)
  have v3 : Y v∈primitiveBack A b 3 := adjointFlag_clock C 2 (Submodule.mem_map_of_mem v2)
  have v4 : Y (Y v)∈primitiveBack A b 4 := adjointFlag_clock C 3 (Submodule.mem_map_of_mem v3)
  have inD : v∈D :=
    Submodule.mem_inf.mpr ⟨primitiveBack_annih ho 6 2 (by decide) v2,
      primitiveBack_annih ho 6 3 (by decide) v3⟩
  have yD : Y v∈D :=
    Submodule.mem_inf.mpr ⟨primitiveBack_annih ho 6 3 (by decide) v3,
      primitiveBack_annih ho 6 4 (by decide) v4⟩
  have sub : U≤D := sup_le lD ((Submodule.span_singleton_le_iff_mem ..).mpr inD)
  have dim : finrank K U=4 := by
    change finrank K (L⊔(K ∙ v) : Submodule K (Fin 18→K))=4
    rw [Submodule.finrank_sup_span_singleton vL,ld]
  have equal : U=D := Submodule.eq_of_le_of_finrank_le sub (by omega)
  have yu : Y v∈U := equal.symm ▸ yD
  have inv : U.map Y≤U := by
    change (L⊔(K ∙ v) : Submodule K (Fin 18→K)).map Y≤U
    rw [Submodule.map_sup]
    apply sup_le (ls.trans (le_sup_left : L≤U))
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_smul]
    exact U.smul_mem s yu
  have bound := actual_minimum_literal_raw_eight_invariant_annihilator_rank_le_three
    strict ho f6 last axis raw eight U (sub.trans (inf_le_left : D≤W)) inv
  omega

/-- The unconditionally contained actual primitive step two has
exact rank two, not all of the rank-three invariant allowed dual. -/
theorem actual_minimum_literal_raw_eight_primitive_two_rank
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8) :
    finrank K (primitiveBack A b 2)=2 := by
  let L := minimumLiteralAllowedDual A b
  have inc : primitiveBack A b 2≤L :=
    actual_minimum_literal_raw_eight_step_two_contained strict ho f6 last axis raw eight
  have dim : finrank K L=3 :=
    (actual_minimum_literal_raw_eight_allowed_dual_ranks strict ho f6 raw eight).1
  have cap := Submodule.finrank_mono inc
  have lowB := back_finrank strict ho 2 (by decide)
  have incB := Submodule.finrank_mono (back_le_primitiveBack (A:=A) (b:=b) 2)
  have low : 2≤finrank K (primitiveBack A b 2) := by omega
  by_contra notTwo
  have three : finrank K (primitiveBack A b 2)=3 := by omega
  have equal : primitiveBack A b 2=L := Submodule.eq_of_le_of_finrank_le inc (by omega)
  have stable : (primitiveBack A b 2).map (diag (reflectedClock A))≤primitiveBack A b 2 := by
    rw [equal]
    exact actual_minimum_literal_raw_allowed_dual_invariant strict ho f6 last axis raw
  have jump := reverse_clock_invariant_gain strict ho 2 (by decide) stable
  have up := actual_minimum_literal_raw_eight_step_three_relative_rank strict ho f6 last axis raw
  have emb := Submodule.finrank_mono
    (le_sup_right : primitiveBack A b 3≤minimumLiteralAllowedDual A b⊔primitiveBack A b 3)
  change finrank K (primitiveBack A b 2)+2 ≤ finrank K (primitiveBack A b 3) at jump
  omega

#print axioms actual_minimum_literal_raw_eight_step_two_contained
#print axioms actual_minimum_literal_raw_eight_primitive_two_rank

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
