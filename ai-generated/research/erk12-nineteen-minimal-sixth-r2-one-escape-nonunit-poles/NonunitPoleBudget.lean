module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.NonunitPoleBudget

theorem protectedSlots (t : Nat) (ht : t ≤ 1) :
    12+(t+2)+(3-t)+2=19 := by omega

theorem thirdCostQuiet {i last : Nat} (inFour : last ≤ i+3)
    (hasThird : i+3 ≤ last) : i+3=last := by omega

theorem finalSuccessors {retained removed : Nat} (retained3 : retained=3)
    (atMostTwo : removed ≤ 2) (topTap : 5 ≤ retained+removed) :
    removed=2 := by omega

theorem pureSpends :
    8+3=11 ∧ 6+5=11 ∧ 4+1=5 ∧ 3+1=4 ∧ 1+2=3 := by decide

end RKCert.Research.ERK12.NonunitPoleBudget
