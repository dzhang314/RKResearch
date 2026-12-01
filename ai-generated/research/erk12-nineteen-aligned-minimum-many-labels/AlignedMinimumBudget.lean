module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.AlignedMinimumBudget

theorem suffixSplit (s : Nat) : s < 4 ∨ 4 ≤ s := by omega

theorem costTransfer (d : Nat) (h : d ≤ 4) :
    1+d ≤ 5 := by omega

theorem shiftedPolynomialRoom (d : Nat) (h : 1 ≤ d) :
    (d+1)-2=d-1 := by omega

theorem twoFailuresAtGradeFour : 2+1+1=4 ∧ 2+2+1=5 := by decide

theorem projectedRepeatOrder {representative donor receiver : Nat}
    (hcopy : representative ≤ donor) (hstrict : donor < receiver) :
    representative < receiver :=
  Nat.lt_of_le_of_lt hcopy hstrict

theorem unitShiftRead (b : Int) : b*0=0 := Int.mul_zero b

end RKCert.Research.ERK12.AlignedMinimumBudget
