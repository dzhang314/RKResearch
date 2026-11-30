module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.QuietUnitTailBudget

theorem availableTail (active : Nat) (h : 12 ≤ active) :
    7 ≤ active ∧ 2 ≤ active-5 := by omega

theorem paidWordCost :
    2+2=4 ∧ 1+2+1=4 ∧ 2+1=3 ∧ 4+7=11 ∧ 5+6=11 := by decide

theorem signedGeometryDiscrepancy (b t : Int) :
    48*(b*t^3)^2 - 36*(b*t^2)*(b*t^4) =
       12*b^2*t^6 := by
  grind

end RKCert.Research.ERK12.QuietUnitTailBudget
