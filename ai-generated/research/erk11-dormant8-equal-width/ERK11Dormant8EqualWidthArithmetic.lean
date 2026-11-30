module

/-! Portable arithmetic at the whole simple equal-width coefficient place. -/@[expose] public section
namespace RKResearch.ERK11Dormant8EqualWidthArithmetic

theorem firstPoolPass :
    ((19*1+23*(7+1) : Int) % 29) = 0 := by decide

theorem actualPairFailures :
    ((7 : Int) % 29) ≠ 0 ∧ ((25 : Int) % 29) ≠ 0 := by decide

end RKResearch.ERK11Dormant8EqualWidthArithmetic
#print axioms RKResearch.ERK11Dormant8EqualWidthArithmetic.firstPoolPass
#print axioms RKResearch.ERK11Dormant8EqualWidthArithmetic.actualPairFailures
