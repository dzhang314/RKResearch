module

public import ERK12WidthEighteenCyclicHigherRealJoin
public import ERK12WidthEighteenCyclicRealRankTwoQuietRaw
public import ERK12WidthEighteenCyclicRankTwoQuietLivingJoin
public import ERK12WidthEighteenCyclicRankTwoActiveJoin

@[expose] public section

/-! # Exclusion of the real cyclic minimum-sextic stratum at width eighteen -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix

noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}

/-- The cyclic minimum-sextic chart is impossible for a strict explicit
real width-eighteen order-twelve tableau. This is independent of the
original raw mask. The eigen and invariant charts are different. -/
theorem actual_real_width_eighteen_minimum_cyclic_false
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) (nonaligned : firstSeed A b ≠ 0)
    (noEigen : ∀ a : ℝ, diag (reflectedClock A) (firstSeed A b) ≠ a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A)) ≤ back A b 1) : False := by
  obtain ⟨U,w,M⟩ := actual_minimum_real_cyclic_head_length_two
    strict ho f6 nonaligned noEigen escape
  by_cases quiet : firstSeed A b 0 = 0
  · by_cases raw : b 0 = 0
    · exact M.real_rank_two_quiet_raw_origin_false strict ho f6 nonaligned noEigen escape raw quiet
    · exact M.real_rank_two_quiet_living_origin_false strict ho f6 nonaligned noEigen escape raw quiet
  · exact M.real_rank_two_active_origin_false strict ho f6 nonaligned noEigen escape quiet

#print axioms actual_real_width_eighteen_minimum_cyclic_false

end

end RKResearch.Certified.Graded.ERK12.WidthEighteen
