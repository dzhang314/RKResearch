module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.FourthRationalAccessory

theorem paidDegrees :
    1+(4+4)=9 ∧ 1+(1+(4+4))=10 ∧ 4+4+3=11 ∧
    4+4+0=8 ∧ 5+6=11 ∧ 5+1=6 ∧ 5+1+1=7 ∧
    7+4=11 ∧ 4+7=11 := by decide

theorem occupiedRanks :
    14-5=9 ∧ 19-14=5 ∧ 5-3=2 ∧
    13-5=8 ∧ 12-4=8 ∧ 19-13=6 ∧ 19-12-1=6 ∧
    6-3=3 ∧ 14-5-1=8 ∧
    13+3=16 ∧ 12+2+2=16 ∧
    12+2+3+2=19 ∧ 12+3+2+2=19 := by decide

theorem poleAlternatives (k t : Nat) (hk : 1 ≤ k) (ht : t ≤ 1)
    (independent : k-1=t+1) : (k=2 ∧ t=0) ∨ (k=3 ∧ t=1) := by
  omega

end RKCert.Research.ERK12.FourthRationalAccessory
