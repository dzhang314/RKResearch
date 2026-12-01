module
public import ERK12WidthEighteenMinimumLiteralRawEightCut11Real
public import ERK12WidthEighteenMinimumLiteralRawEightCut13
public import ERK12WidthEighteenMinimumLiteralRawEightCut12
public import ERK12WidthEighteenMinimumLiteralRawEightInternal

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}

/-- The original width-eighteen entirely-raw minimum-axis chart
does not have exactly eight internal zero weights. This does
not exclude other physical charts or a larger raw count. -/
theorem actual_real_minimum_literal_entire_raw_exact_eight_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=ℝ) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8) :
    False := by
  obtain ⟨ix,E,lo,hi,_⟩ :=
    actual_minimum_literal_entirely_raw_eight_timing_without_cuts13_14 strict ho f6 last axis raw eight
  by_cases left : (ix 2).val=11
  · exact actual_real_minimum_literal_raw_eight_cut11_false strict ho f6 last axis raw eight E left
  · exact actual_minimum_literal_raw_eight_cut12_false strict ho f6 last axis raw eight E (by omega)

/-- The same actual minimum literal-axis entirely-raw case
therefore needs at least nine original internal zero weights. -/
theorem actual_real_minimum_literal_entire_raw_at_least_nine_internal
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=ℝ) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) :
    9≤((physicalZeroSites b).erase 0).card := by
  have lower := actual_minimum_literal_entire_raw_at_least_eight_internal strict ho f6 last axis raw
  by_contra h
  exact actual_real_minimum_literal_entire_raw_exact_eight_false strict ho f6 last axis raw (by omega)

#print axioms actual_real_minimum_literal_entire_raw_exact_eight_false
#print axioms actual_real_minimum_literal_entire_raw_at_least_nine_internal

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
