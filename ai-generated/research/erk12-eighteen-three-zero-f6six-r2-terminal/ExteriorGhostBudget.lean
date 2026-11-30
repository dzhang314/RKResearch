module

public import Init

@[expose] public section

namespace RKResearch.ERK12ExteriorGhost

theorem coreBudget (supported : Nat) (hl : 2 ≤ supported) (hu : supported ≤ 3) :
    supported = 2 ∨ supported = 3 := by omega

theorem actualExteriorBudget (s exterior : Nat)
    (hs : s = 2 ∨ s = 3) (h : 2 + s + exterior = 18) :
    (s = 2 ∧ exterior = 14) ∨ (s = 3 ∧ exterior = 13) := by omega

theorem degreeSaturation (singles doubles n : Nat)
    (huse : n = singles + 2 * doubles) (hdegree : singles + 2 * doubles ≤ 14)
    (hphysical : 14 ≤ n) :
    n = 14 ∧ singles + 2 * doubles = 14 := by omega

theorem allDoubleAtSeven (single double : Nat)
    (hused : single + 2 * double = 14) (hlabel : single + double ≤ 7) :
    single = 0 ∧ double = 7 := by omega

theorem actualEarlyCut (mask early : Nat)
    (hmask : mask ≤ 3) (hrows : mask + 1 + early = 12) :
    8 ≤ early ∧ 6 ≤ early ∧ 2 ≤ early - 5 := by omega

end RKResearch.ERK12ExteriorGhost

#print axioms RKResearch.ERK12ExteriorGhost.coreBudget
#print axioms RKResearch.ERK12ExteriorGhost.actualExteriorBudget
#print axioms RKResearch.ERK12ExteriorGhost.degreeSaturation
#print axioms RKResearch.ERK12ExteriorGhost.allDoubleAtSeven
#print axioms RKResearch.ERK12ExteriorGhost.actualEarlyCut
