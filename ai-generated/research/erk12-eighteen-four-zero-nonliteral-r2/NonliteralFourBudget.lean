module

public import Init

@[expose] public section

namespace RKResearch.ERK12NonliteralFour

theorem rawReadCount (exception rawRead : Nat) (h : exception ≤ 1)
    (hr : exception + rawRead = 2) :
    (exception = 0 ∧ rawRead = 2) ∨ (exception = 1 ∧ rawRead = 1) := by omega

theorem exteriorFeatures (mask exterior : Nat) (hm : mask = 2 ∨ mask = 3)
    (h : 2 + mask + exterior = 18) :
    (mask = 2 ∧ exterior = 14) ∨ (mask = 3 ∧ exterior = 13) := by omega

theorem oneSpareDormant (spare remaining : Nat) (h : spare = 2)
    (usedAtZero : 1 ≤ spare - remaining) (hr : remaining ≤ spare) :
    remaining ≤ 1 := by omega

theorem earlyEight (early : Nat) (h : early + 3 + 1 = 12) : early = 8 := by omega

end RKResearch.ERK12NonliteralFour

#print axioms RKResearch.ERK12NonliteralFour.rawReadCount
#print axioms RKResearch.ERK12NonliteralFour.exteriorFeatures
#print axioms RKResearch.ERK12NonliteralFour.oneSpareDormant
#print axioms RKResearch.ERK12NonliteralFour.earlyEight
