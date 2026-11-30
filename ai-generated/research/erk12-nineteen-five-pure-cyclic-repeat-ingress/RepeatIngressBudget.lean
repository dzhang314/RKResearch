module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.RepeatIngressBudget

theorem balancedCensus (labels active raw : Nat)
    (enough : 6 ≤ labels) (paired : 2*labels ≤ active)
    (rawFloor : 4 ≤ raw) (budget : active+raw ≤ 19) :
    labels=6 ∨ labels=7 := by omega

theorem sevenSlack (sites : Nat) (atLeastPairs : 14 ≤ sites) (ceiling : sites ≤ 15) :
    sites=14 ∨ sites=15 := by omega

theorem aLowFactor {a b total : Nat} (budget : a+b ≤ total) (order : total ≤ 11) :
    a ≤ 5 ∨ b ≤ 5 := by omega

theorem genuineSpends :
    1+5+5=11 ∧ 5+6=11 ∧ 7+6=13 ∧ 19-13=6 ∧ 5+6=11 := by decide

end RKCert.Research.ERK12.RepeatIngressBudget
