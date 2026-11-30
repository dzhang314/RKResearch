module

public import Init

@[expose] public section
namespace RKResearch.ERK12NonalignedCyclic

/-- Cleared quartic-detector top coefficient: the scalar residual terms
cancel, leaving the leading coefficient of the lower genuine pivot. -/
theorem topCancel (p q a b : Int) :
    p * (a - q * b) - q * (-(p * b)) = p * a := by
  grind

/-- With six actual suffix sites, the five strictly positive ordinary
power tests can include the entire complement of a zero clock. -/
theorem positiveWordBudget (j : Nat) (hj : j ≤ 5) :
    6 + j ≤ 11 := by omega

theorem delayedAdvanceBudget (j : Nat) (hj : j ≤ 4) :
    7 + j ≤ 11 ∧ 6 + (j + 1) ≤ 11 := by omega

#print axioms topCancel
#print axioms positiveWordBudget
#print axioms delayedAdvanceBudget

end RKResearch.ERK12NonalignedCyclic
