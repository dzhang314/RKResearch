module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.InvariantSecondProductFold

theorem gradeFourProduct : 4+4+2 ≤ 11 := by decide

theorem atMostOneHighFactor (a b total : Nat)
    (budget : total ≤ 11) (embedded : a+b ≤ total) :
    a ≤ 6 ∨ b ≤ 6 := by omega

theorem copyStrict (representative copy receiver : Nat)
    (later : representative ≤ copy) (causal : copy < receiver) :
    representative < receiver := by omega

theorem isotropicSupport (n k d positive negative : Nat)
    (rank : n ≤ d+k+1) (decomp : positive+negative=n)
    (posBound : d ≤ positive) (negBound : d ≤ negative) :
    n ≤ 2*(k+1) := by omega

theorem smallUnitConstant (n d positive negative : Nat)
    (small : n ≤ 3) (decomp : positive+negative=n)
    (posBound : d ≤ positive) (negBound : d ≤ negative)
    (constant : 1 ≤ d) : d=1 := by omega

theorem finalSupportCensus (n k : Nat)
    (low : 1 ≤ k) (high : k ≤ 2) (nonnull : 4 ≤ n)
    (isotropic : n ≤ 2*(k+1)) :
    (k=1 ∧ n=4) ∨ (k=2 ∧ 4 ≤ n ∧ n ≤ 6) := by omega

end RKCert.Research.ERK12.InvariantSecondProductFold
