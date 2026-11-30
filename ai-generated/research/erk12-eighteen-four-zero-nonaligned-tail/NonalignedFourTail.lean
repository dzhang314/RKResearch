module

public import Init

@[expose] public section

namespace RKResearch.ERK12NonalignedFourTail

/-- Quartic donor determinant: multiplying cubic by linear versus
quadratic by linear isolates this nonzero degree-four coefficient. -/
theorem fourthCoefficient (half a lead : Int)
    (hh : half ≠ 0) (ha : a ≠ 0) (hl : lead ≠ 0) :
    half * a * lead ≠ 0 := by
  exact Int.mul_ne_zero (Int.mul_ne_zero hh ha) hl

/-- The last rational coefficient in the two-live-donor pivot can
be cleared, and is nonzero without any condition on either clock
other than the original distinct nonzero first clock. -/
theorem clearedKappa (t a : Int) (ht : t ≠ 0) (ha : t ≠ a) :
    -t * (t-a) ≠ 0 := by
  exact Int.mul_ne_zero (by omega) (by omega)

theorem oneDonorEvaluation (t : Int) :
    3*t*t - (2*t)*(2*t) = -(t*t) := by
  grind

theorem cyclicSuccessorBudget (tail succ : Nat)
    (ht : tail = 6) (hs : succ < tail) :
    succ ≤ 5 ∧ ∀ j ≤ succ, 6+j ≤ 11 := by
  constructor
  · omega
  · intro j hj
    omega

theorem twoMeasureSuccessorBudget (tail succ : Nat)
    (ht : tail = 5) (hs : succ < tail) :
    succ ≤ 4 ∧ ∀ j ≤ succ, 6+j ≤ 10 := by
  constructor
  · omega
  · intro j hj
    omega

/-- A terminal copy removal is distinct from paid deletion of a
raw pure axis. It takes the same reveal budget in either setting. -/
theorem originalRevealBudget (tail duplicate rawRemoved earlyRows maskRank : Nat)
    (hs : tail+duplicate = 6) (hp : earlyRows+tail+duplicate+rawRemoved = 18)
    (hm : maskRank+rawRemoved ≤ 3) :
    8 ≤ earlyRows-maskRank-1 := by omega

#print axioms fourthCoefficient
#print axioms clearedKappa
#print axioms oneDonorEvaluation
#print axioms cyclicSuccessorBudget
#print axioms twoMeasureSuccessorBudget
#print axioms originalRevealBudget

end RKResearch.ERK12NonalignedFourTail
