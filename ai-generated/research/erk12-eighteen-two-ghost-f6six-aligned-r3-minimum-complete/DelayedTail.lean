module

public import Init

@[expose] public section
namespace RKResearch.ERK12AlignedMinimumR3

/-- First head moments: a mark from the bank of three true grade-five
inputs suffices to let the ordinary order-twelve output pay every
exterior power through eight. -/
theorem firstHeadBudget (j : Nat) (hj : j ≤ 8) :
    ∃ marked exterior : Nat,
      marked ≤ 2 ∧ exterior ≤ 6 ∧ marked + exterior = j := by
  refine ⟨min j 2, j - min j 2, ?_, ?_, ?_⟩ <;> omega

/-- Second head moments: distribute the same actual grade-five
marked generators between the two factors before using the output. -/
theorem secondHeadBudget (j : Nat) (hj : j ≤ 5) :
    ∃ marked₁ marked₂ exterior : Nat,
      marked₁ ≤ 2 ∧ marked₂ ≤ 2 ∧ exterior ≤ 1 ∧
        marked₁ + marked₂ + exterior = j := by
  refine ⟨min j 2, min (j - min j 2) 2,
    j - min j 2 - min (j - min j 2) 2, ?_, ?_, ?_, ?_⟩ <;> omega

/-- If a latest raw ghost were in position 13 or later, at least
five of ten distinct living head labels must have been seen before
it, even without any global distinct-clock premise. -/
theorem lateGhostHeadCount (g earlier later : Nat)
    (hg : 13 ≤ g) (room : later ≤ 18 - g)
    (labels : 10 ≤ earlier + later) : 5 ≤ earlier := by
  omega

/-- The four exterior rows strictly following the earliest possible
marker can all be tested by the paid scalar comparison after one
advance; the primitive is still a grade-seven input there. -/
theorem lateMarkerBudget (start j : Nat) (hstart : 13 ≤ start)
    (hj : j ≤ 3) :
    (17 - start ≤ 4) ∧ 7 + (j + 1) ≤ 11 ∧ 6 + (j + 2) ≤ 11 := by
  omega

/-- The beginning of the late suffix leaves more than the seven
effective nonorigin tests required by the fixed forward rule. -/
theorem earlyRevealBudget (living raw : Nat)
    (cut : living + raw = 12) (hraw : raw = 2) :
    9 ≤ living - 1 ∧ 7 ≤ living - 1 := by
  omega

#print axioms firstHeadBudget
#print axioms secondHeadBudget
#print axioms lateGhostHeadCount
#print axioms lateMarkerBudget
#print axioms earlyRevealBudget

end RKResearch.ERK12AlignedMinimumR3
