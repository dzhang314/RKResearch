module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.LocalizedAccessoryBudget

theorem gradeBudget :
    1+4+6=11 ∧ 3+4+4=11 ∧ 4+4+3=11 ∧
    4+7=11 ∧ 4+1+1=6 ∧ 4+2+1=7 ∧ 7+4=11 := by decide

theorem quietBudget (k : Nat) (hk : 1 ≤ k) (hK : k ≤ 2) :
    11 ≤ 13-k ∧ 13-k ≤ 12 ∧ 19-(13-k)-k=6 := by omega

theorem supportBudget (s f : Nat) (hf : 2 ≤ f) (hF : f ≤ 4)
    (h : s-1 ≤ 1+(4-f)) : s ≤ 6-f ∧ (f=3 → s ≤ 3) := by omega

theorem precedesRepresentative {donor earliest recv : Nat}
    (first : earliest ≤ donor) (liveTap : donor < recv) :
    earliest < recv := Nat.lt_of_le_of_lt first liveTap

theorem noOwnClockPredecessor {donor rep : Nat}
    (first : rep ≤ donor) : ¬ donor < rep := Nat.not_lt_of_ge first

end RKCert.Research.ERK12.LocalizedAccessoryBudget
