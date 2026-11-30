module

public import Init

@[expose] public section
namespace RKResearch.ERK12ThreeZeroTwoForeign

theorem saturatedLiving (models foreign origin terminal : Nat)
    (modelBound : 10 ≤ models) (foreignBound : 3 ≤ foreign)
    (originOne : origin = 1) (terminalOne : terminal = 1)
    (total : models + foreign + origin + terminal = 15) :
    models = 10 ∧ foreign = 3 := by omega

theorem actualProductBudget :
    (2 : Nat) + 4 = 6 ∧ 3 + 4 + 4 = 11 ∧ 3 + 4 = 7 := by decide

theorem rawOneRoom (raw onClock : Nat)
    (needPair : 2 ≤ onClock) (hasOther : onClock < raw)
    (total : raw = 3) : onClock = 2 := by omega

#print axioms saturatedLiving
#print axioms actualProductBudget
#print axioms rawOneRoom

end RKResearch.ERK12ThreeZeroTwoForeign
