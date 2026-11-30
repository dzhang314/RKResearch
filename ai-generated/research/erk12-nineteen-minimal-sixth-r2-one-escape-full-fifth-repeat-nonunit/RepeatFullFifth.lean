module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.RepeatFullFifth

theorem activeReplication (n rank lost : Nat)
    (localRank : rank ≤ 2) (localRows : lost ≤ 1)
    (dimension : n ≤ rank+lost) : n ≤ 3 := by omega

theorem onlyTwoFolds (n folds : Nat) (maxPeers : n ≤ 3)
    (oneRetained : folds+1 ≤ n) : folds ≤ 2 := by omega

theorem paidQuietPivots :
    1+2+1=4 ∧ 1+3+1=5 ∧ 2+1+1=4 ∧ 4+6≤11 := by decide

theorem originalPoolsLeadReveals (m tail anchor : Nat)
    (enough : 12 ≤ m) (later : tail ≤ 3) (origin : anchor ≤ 1) :
    8 ≤ m-tail-anchor := by omega

theorem weightSeparator (a b : Int)
    (one : 3*a+2*b=0) (two : 4*a+3*b=0) : a=0 ∧ b=0 := by omega

end RKCert.Research.ERK12.RepeatFullFifth
