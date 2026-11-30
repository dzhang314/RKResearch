module

public import Init

@[expose] public section
namespace RKResearch.ERK12ThreeZeroPureCore

/-- Seven fixed scores and two additional living reads per
nonzero locally paired head force exactly four head labels. -/
theorem saturatedQuartet (labels : Nat) (lo : 4 ≤ labels)
    (rooms : 7 + 2 * labels ≤ 15) : labels = 4 := by omega

/-- A cut missing a model node and with no completion after its
first opening cannot supply eight effective reveals with only
one possible exterior head mark. -/
theorem deficitBudget (openings other : Nat)
    (missing : openings < 5) (onlyZeroMark : other ≤ 1) :
    openings + other < 8 := by omega

theorem actualSuffixBudget (g : Nat) (hg : 13 ≤ g) :
    18 - g ≤ 5 ∧ 17 - g ≤ 4 := by omega

#print axioms saturatedQuartet
#print axioms deficitBudget
#print axioms actualSuffixBudget

end RKResearch.ERK12ThreeZeroPureCore
