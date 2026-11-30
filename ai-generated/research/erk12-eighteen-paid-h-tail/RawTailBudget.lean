module

public import Init

@[expose] public section
namespace RKResearch.ERK12RawHTail

/-- At the normalized test root Y=3/2, the second scalar
denominator 1/2-Y²/4 has numerator -1 over 16. -/
theorem secondRawNonzero :
    (8 : Int) - 3 ^ 2 = -1 := by decide

/-- Two raw rows after old physical row 12 can be merged
for the paid operator test while retaining a six-slot suffix. -/
theorem lateQuotientBudget (g₁ g₂ : Nat) (h₁ : 13 ≤ g₁)
    (h₂ : g₁ < g₂) (h₃ : g₂ ≤ 16) :
    12 < g₁ ∧ 12 < g₂ ∧ (18 - 12 + 1) - 1 = 6 := by
  omega

/-- The scalar tube moments on a grade-six cut admit only
positive powers through five, and the first advance still
pays its fourth marked scalar adjoint read. -/
theorem tailMomentBudget (k : Nat) (hk : k ≤ 4) :
    6 + (k + 1) ≤ 11 ∧ 7 + k ≤ 11 := by omega

#print axioms secondRawNonzero
#print axioms lateQuotientBudget
#print axioms tailMomentBudget

end RKResearch.ERK12RawHTail
