module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5ZeroPoolEscapingJoin

theorem lowerRankTriples (f₄ f₅ : Nat)
    (h₄ : 2 ≤ f₄ ∧ f₄ ≤ 3) (h₅ : f₄ + 1 ≤ f₅ ∧ f₅ ≤ 4) :
    (f₄ = 2 ∧ f₅ = 3) ∨ (f₄ = 2 ∧ f₅ = 4) ∨ (f₄ = 3 ∧ f₅ = 4) := by
  omega

theorem ordinalFirstThreeOrLate (i : Nat) (h : i < 7) :
    i < 3 ∨ (3 ≤ i ∧ i < 7) := by
  omega

theorem exactRemainingFlag (f₄ f₅ : Nat)
    (h₄ : 2 ≤ f₄ ∧ f₄ ≤ 3) (h₅ : f₄ + 1 ≤ f₅ ∧ f₅ ≤ 4)
    (notFourthFull : f₄ ≠ 3) (notFifthShort : f₅ ≠ 3) :
    f₄ = 2 ∧ f₅ = 4 := by
  omega

end RKResearch.DIRK14.M5ZeroPoolEscapingJoin

#print axioms RKResearch.DIRK14.M5ZeroPoolEscapingJoin.lowerRankTriples
#print axioms RKResearch.DIRK14.M5ZeroPoolEscapingJoin.exactRemainingFlag
