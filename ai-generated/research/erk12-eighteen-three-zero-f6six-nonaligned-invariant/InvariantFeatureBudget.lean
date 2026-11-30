module

public import Init

@[expose] public section
namespace RKResearch.ERK12InvariantFeature

/-- The rank-one raw-donor primitive subtraction. -/
theorem donorGate (u v : Int) :
    v ^ 4 - 2 * u * v ^ 3 + u ^ 2 * v ^ 2 = v ^ 2 * (v - u) ^ 2 := by
  grind

theorem exactFeatureBudget (features masks physical : Nat)
    (rank : features + masks = 16) (raw : masks = 3) (live : physical = 15) :
    features = 13 ∧ physical - features = 2 := by omega

theorem measuredPrefix (features trailing : Nat) (count : features = 13)
    (markerAndLater : trailing ≤ 2) : 11 ≤ features - trailing := by omega

#print axioms donorGate
#print axioms exactFeatureBudget
#print axioms measuredPrefix

end RKResearch.ERK12InvariantFeature
