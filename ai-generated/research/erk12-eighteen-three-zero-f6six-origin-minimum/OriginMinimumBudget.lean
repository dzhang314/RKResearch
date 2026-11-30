module

public import Init

@[expose] public section
namespace RKResearch.ERK12ThreeZeroOriginMinimum

theorem rawOriginBudget (l : Nat) (count : l + 3 = 12) : 9 ≤ l := by
  omega

theorem activeComparisonBudget (head active : Nat)
    (effectiveHead : 7 ≤ head) (extra : head ≤ active + 1) :
    6 ≤ active := by omega

theorem lateCubicBudget (g earlier later : Nat)
    (late : 13 ≤ g) (slots : later ≤ 18 - g) (heads : 10 ≤ earlier + later) :
    5 ≤ earlier := by omega

#print axioms rawOriginBudget
#print axioms activeComparisonBudget
#print axioms lateCubicBudget

end RKResearch.ERK12ThreeZeroOriginMinimum
