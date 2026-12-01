module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.FourLabelBudget

theorem quotientSpace : 19-4=15 ∧ 6-4=2 ∧ 4+1=5 := by decide

theorem primitiveDegree (r m : Nat) (hr : r ≤ m) (_hp : 1 ≤ r) :
    2 + 2*(r-1) - 1 ≤ 2*m-1 := by omega

theorem twoRowsArePaid : 2*2-1 = 3 ∧ 3 ≤ 4 := by decide

theorem exactSuffixRefund (r d : Nat) (hr : r ≤ 5) (hd : d ≤ 5-r) :
    (13-d)-1-1-(5-r-d) = 6+r := by omega

end RKCert.Research.ERK12.FourLabelBudget
