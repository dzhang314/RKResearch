module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.FourthPolePrune

theorem rankSpends :
    19-4=15 ∧ 19-3=16 ∧ 19-2=17 ∧ 19-1=18 ∧
    4+4=8 ∧ 8+3=11 ∧ 7+4=11 ∧ 6+5=11 := by decide

theorem tooLargeIsotropic (k : Nat) (hk : 3 ≤ k) :
    k < 2*(k-1) := by omega

theorem noDisjointInsertions {a b root : Nat}
    (first : 8 ≤ a) (second : 8 ≤ b) (budget : root ≤ 11) :
    ¬ (a+1)+(b+1) ≤ root := by omega

theorem outsideContextBudget {subtree root : Nat}
    (h : 8 ≤ subtree) (limit : root ≤ 11) :
    root-subtree ≤ 3 := by omega

theorem copyStrict {donor removed recv : Nat}
    (reconstructs : donor < removed) (taps : removed < recv) :
    donor < recv := Nat.lt_trans reconstructs taps

end RKCert.Research.ERK12.FourthPolePrune
