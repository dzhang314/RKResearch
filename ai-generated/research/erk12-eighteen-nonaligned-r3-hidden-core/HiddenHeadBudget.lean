module

public import Init

@[expose] public section

namespace RKResearch.ERK12HiddenHead

theorem enoughLivingLabels (n r : Nat) (hr : 3 ≤ r) (h : r ≤ n)
    (hsmall : n ≤ 9 → n ≤ 2) : 10 ≤ n := by omega

theorem factorDegreeBudget (p q : Nat) (hp : p ≤ 3) (hq : q ≤ 4) :
    p + q ≤ 7 ∧ p + 2 ≤ 5 := by omega

theorem quarticSquarePaid (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    4 + 4 ≤ 8 ∧ a + b ≤ 2 := by omega

theorem cubicMarkedProductPaid (n : Nat) (hn : n ≤ 2) :
    3 + 5 ≤ 8 ∧ 3 + n ≤ 5 := by omega

theorem paidMomentExponent (j : Nat) (hj : j ≤ 8) :
    (∃ q : Nat, q ≤ 7 ∧ (j = q ∨ j = 1 + q)) ∧ 3 + j ≤ 11 := by
  constructor
  · exact ⟨j - 1, by omega, by omega⟩
  · omega

end RKResearch.ERK12HiddenHead

#print axioms RKResearch.ERK12HiddenHead.enoughLivingLabels
#print axioms RKResearch.ERK12HiddenHead.factorDegreeBudget
#print axioms RKResearch.ERK12HiddenHead.quarticSquarePaid
#print axioms RKResearch.ERK12HiddenHead.cubicMarkedProductPaid
#print axioms RKResearch.ERK12HiddenHead.paidMomentExponent
