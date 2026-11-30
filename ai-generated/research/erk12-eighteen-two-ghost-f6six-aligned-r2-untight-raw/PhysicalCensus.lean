module

public import Init

@[expose] public section
namespace RKResearch.ERK12AlignedUntightRaw

theorem twoLiveMarks (e r origin : Nat) (ho : origin ≤ 1)
    (hr : e+r ≤ origin) :
    17 ≤ 17-e-r+origin := by omega

theorem spareAtRawMark (living : Nat)
    (physical : living=16) :
    living-(2*5+3+2)=1 := by omega

theorem threeCompletions (tripleNodes coreNodes : Nat)
    (h₁ : tripleNodes ≤ 1) (h₂ : coreNodes ≤ 1) :
    3 ≤ 5-tripleNodes-coreNodes := by omega

theorem thirdRootBound (completions : Nat) (h : 3 ≤ completions) :
    4 ≤ completions+2-1 := by omega

theorem atMostThreeAtCore (fiber : Nat) (h : fiber+2*4+3+2 ≤ 16) :
    fiber ≤ 3 := by omega

end RKResearch.ERK12AlignedUntightRaw

#print axioms RKResearch.ERK12AlignedUntightRaw.twoLiveMarks
#print axioms RKResearch.ERK12AlignedUntightRaw.spareAtRawMark
#print axioms RKResearch.ERK12AlignedUntightRaw.threeCompletions
#print axioms RKResearch.ERK12AlignedUntightRaw.thirdRootBound
#print axioms RKResearch.ERK12AlignedUntightRaw.atMostThreeAtCore
