module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.LocalizedWeightedBudget

theorem trueGrades :
    1+2+1=4 ∧ 1+2+2=5 ∧ 1+3+1=5 ∧ 4<5 := by decide

theorem firstTwoRevealBudget (n : Nat) (h : 4 ≤ n ∧ n ≤ 5) :
    1 ≤ n-3 ∧ n-3 ≤ 2 := by omega

theorem inletDeterminant :
    ((List.range 6).all fun m : Nat =>
      (m+3)^2-(m+2)*(m+4)==1) = true := by decide

end RKCert.Research.ERK12.LocalizedWeightedBudget
