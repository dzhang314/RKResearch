module

public import Init

/-! Complete norm products in the marked seventh star-head/arithmetic-rear proof. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineQuinticSharedSeventhMixedEnds
def normUnit (p w i a : Nat) : Bool :=
  decide (1 < p ∧ 0 < w ∧ w < p ∧ 0 < i ∧ i < p ∧ w*i=1+p*a)
theorem affineAt1009 : normUnit 1009 77 629 48 = true := by decide
theorem affineAt20353 : normUnit 20353 3859 11677 2214 = true := by decide
theorem cubicAt1009 : normUnit 1009 593 895 526 = true := by decide
theorem cubicAt20353 : normUnit 20353 19397 14328 13655 = true := by decide
theorem lostA14511At20353 : normUnit 20353 7059 9806 3401 = true := by decide
theorem lostA441At1009 : normUnit 1009 706 333 233 = true := by decide
theorem lostA572At1009 : normUnit 1009 303 676 203 = true := by decide
theorem lostA5846At20353 : normUnit 20353 13729 10917 7364 = true := by decide
end RKCert.Portable.SDIRK8AffineQuinticSharedSeventhMixedEnds
end
