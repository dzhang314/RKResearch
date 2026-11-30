module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.BackwardDispatch

theorem genuineMinimumContradiction (gain : Nat) (h₁ : gain ≤ 1+1)
    (h₂ : 3 ≤ gain) : False := by omega

theorem lowerInvariantContradiction (gain : Nat) (h₁ : gain = 1)
    (h₂ : 2 ≤ gain) : False := by omega

theorem physicalMultiplicity :
    3+2+1=6 ∧ 1+3+3=7 ∧ 2+1+1=4 ∧ 1+2+2=5 := by decide

end RKCert.Research.ERK12.BackwardDispatch
