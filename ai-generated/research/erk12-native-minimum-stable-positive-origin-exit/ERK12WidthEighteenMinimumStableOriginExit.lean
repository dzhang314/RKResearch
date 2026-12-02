module

public import ERK12WidthEighteenMinimumStableOriginGeometry
public import ERK12WidthEighteenAlignedStableSevenExit

@[expose] public section

/-! # Stable high-zero minimum charts have no raw-origin sextic debit -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The positive original numerical-to-pure raw sextic debit
is impossible in an aligned stable minimum chart with at least
six original zero weights. The exact-six case is included.
The argument allows repeated physical unit nodes. -/
theorem actual_minimum_aligned_stable_high_zeros_positive_origin_false
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (first : firstSeed A b=0)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    (many : 6 ≤ (physicalZeroSites b).card)
    (debit : WidthGhostRank A b 6 <
      finrank K (ghostSpace b ⊓ treeSpace A 6 : Submodule K (Fin 18 → K))) :
    False := by
  obtain ⟨t,last⟩ := exists_lastActive ho (by decide)
  obtain ⟨U,w,F⟩ :=
    actual_minimum_aligned_stable_positive_origin_frame strict ho f6 last first same many debit
  have k6 : WidthGhostRank A b 6=3 := by
    change finrank K (zeroSpace A 6⊓ghostSpace b : Submodule K (Fin 18→K))=3
    rw [←same]
    exact ((actual_minimum_stable_raw_high_census strict ho f6 same).2.2 many).1
  have prot := actual_minimum_protected_aligned strict ho last F.delayed
  obtain ⟨Q,ker,cut,sat⟩ :=
    actual_minimum_aligned_stable_positive_origin_saturated_retraction strict ho f6 k6 last F same
  obtain ⟨active,distinct⟩ :=
    actual_minimum_aligned_stable_positive_origin_active_distinct_retained strict ho f6 k6 last F Q sat
  have dual : diag b w∈annih (treeSpace A 6) :=
    paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) (Submodule.mem_map_of_mem F.quintic)
  exact actual_minimum_retained_distinct_active_newton_false strict ho f6 F.delayed prot Q sat.physical
    ker dual (mul_ne_zero last.live F.terminal) active distinct

/-- An aligned stable minimum chart with exactly six original zero
weights has no additional grade-six raw numerical origin direction.
This is a classification, not yet an exclusion of the exact-six chart. -/
theorem actual_minimum_aligned_stable_six_raw_origin_free
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (first : firstSeed A b=0)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    (six : (physicalZeroSites b).card=6) :
    (ghostSpace b ⊓ treeSpace A 6 : Submodule K (Fin 18 → K)) = zeroSpace A 6 ⊓ ghostSpace b := by
  have cap : finrank K (ghostSpace b ⊓ treeSpace A 6 : Submodule K (Fin 18 → K))≤
      WidthGhostRank A b 6 := by
    by_contra! debit
    exact actual_minimum_aligned_stable_high_zeros_positive_origin_false
      strict ho f6 first same (by omega) debit
  have inc : (zeroSpace A 6⊓ghostSpace b : Submodule K (Fin 18→K))≤
      ghostSpace b⊓treeSpace A 6 :=
    le_inf inf_le_right (inf_le_left.trans (zeroSpace_le_treeSpace A 6))
  exact (Submodule.eq_of_le_of_finrank_le inc cap).symm

#print axioms actual_minimum_aligned_stable_high_zeros_positive_origin_false
#print axioms actual_minimum_aligned_stable_six_raw_origin_free

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
