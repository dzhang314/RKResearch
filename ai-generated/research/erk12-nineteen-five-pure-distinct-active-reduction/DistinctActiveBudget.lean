module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.DistinctActiveBudget

theorem survivorCounts (m q raw : Nat)
    (slots : m+q=19) (floor : 13 ≤ m)
    (rawFloor : 4 ≤ raw) (someQuietLive : raw+1 ≤ q) :
    (m=13 ∨ m=14) ∧ (m=14 → raw=4 ∧ q=5) := by omega

theorem paidCaps :
    1+4+6=11 ∧ 4+6=10 ∧ 5+6=11 ∧
    12-7=5 ∧ 14-7=7 ∧ 13-7=6 ∧ 5-4=1 := by decide

def openingIdentity (t : Int) : Bool :=
  3*t^2-2*t^3-(4*t^3-3*t^4) == 3*t^2*(t-1)^2

theorem openingGrid :
    ((List.range 5).all (fun t => openingIdentity t))=true := by decide

theorem productDegrees :
    2*13-14=12 ∧ 2*14-14=14 ∧
    5+5=10 ∧ 14-6=8 ∧ 15-8+2=9 ∧
    14+5=19 := by decide

theorem placement {last : Nat} (afterFirst : 4 < last)
    (notTooLate : last ≤ 6) : last=5 ∨ last=6 := by omega

end RKCert.Research.ERK12.DistinctActiveBudget
