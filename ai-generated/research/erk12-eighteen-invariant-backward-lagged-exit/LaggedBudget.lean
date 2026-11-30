module

public import Init

@[expose] public section
namespace RKResearch.ERKInvariantBackwardLagged

/-- The Hermite debit of floor((n+1)/2) factors through the preceding
increment and at most the highest new primitive column. The latter is
needed only at odd n. -/
theorem precedingIncrement
    (n previous current target : Nat)
    (upper : target ≤ current + (current - previous) + n % 2)
    (hermite : current + (n + 1) / 2 ≤ target) :
    n / 2 ≤ current - previous := by
  omega

/-- Exactly the scalar primitive degrees admitted to the causal detector. -/
theorem primitiveParity (n g : Nat) (paid : g ≤ 2 * ((n + 1) / 2)) :
    g ≤ n ∨ (n % 2 = 1 ∧ g = n + 1) := by
  omega

/-- The sharp width-eighteen grade-four/grade-five backward ranks
cannot pay the invariant Hermite rent. -/
theorem sharpFive (target : Nat)
    (advanceAndTop : target ≤ 4 + (4 - 3) + 1)
    (hermite : 4 + 3 ≤ target) : False := by
  omega

#print axioms precedingIncrement
#print axioms primitiveParity
#print axioms sharpFive

end RKResearch.ERKInvariantBackwardLagged
