module

public import Init

@[expose] public section

namespace RKResearch.ERK12AlignedRawTail

/-- Any square mark through 2*r-1 can be split between
two true degree-five head inputs, and at most one extra clock. -/
theorem squareMarks (r j : Nat) (hr : 2 ≤ r) (hj : j ≤ 2 * r - 1) :
    ∃ a b c : Nat, a < r ∧ b < r ∧ c ≤ 1 ∧ j = a + b + c := by
  by_cases ha : j < r
  · exact ⟨j, 0, 0, ha, by omega, by omega, by omega⟩
  by_cases hb : j - (r-1) < r
  · exact ⟨r-1, j-(r-1), 0, by omega, hb, by omega, by omega⟩
  · exact ⟨r-1, r-1, 1, by omega, by omega, by omega, by omega⟩

/-- The mark lower bound is incompatible with five terminal successor
slots when each nonzero living read requires a second same-clock slot. -/
theorem noLivingAdvance (r labels nonzeroClockLabels slots : Nat)
    (hr : 2 ≤ r) (hn : 2*r+1 ≤ labels)
    (hs : slots ≤ 5) (hp : 2*nonzeroClockLabels ≤ slots) :
    ¬ labels ≤ nonzeroClockLabels + r := by
  omega

/-- Every removed late row pays one dimension of the original raw
kernel lost at that same cut. This exactly protects the reveal budget. -/
theorem revealBudget (r k removedEarlyLoss maskRank rows : Nat)
    (hrk : k + r = 5) (hrows : rows + removedEarlyLoss = 12)
    (hm : maskRank + removedEarlyLoss ≤ k) :
    6+r ≤ rows - maskRank - 1 := by
  omega

theorem stableTailAfterOrigin (removed : Nat) (h : removed ≤ 3) :
    1 < 18 - removed - 5 := by
  omega

/-- With a rank-one raw quotient and the origin anchor, absence of
a model constant bounds the full prefix by seven effective reveals. -/
theorem modelConstantRequired (model foreign origin : Nat)
    (hm : model ≤ 5) (hf : foreign ≤ 1) (ho : origin ≤ 1) :
    ¬ 8 ≤ model + foreign + origin := by
  omega

theorem threeEventsAfterOpenings (openings reveals : Nat)
    (ho : openings = 5) (hr : 8 ≤ reveals) :
    3 ≤ reveals - openings := by
  omega

#print axioms squareMarks
#print axioms noLivingAdvance
#print axioms revealBudget
#print axioms stableTailAfterOrigin
#print axioms modelConstantRequired
#print axioms threeEventsAfterOpenings

end RKResearch.ERK12AlignedRawTail
