module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.RankOneForwardCore

def firstFailureGrades : List Nat :=
  [1,2,3].map fun k => max (2+k) 4 + 1

def earlyHeadGrades : List Nat :=
  [0,1,2].map fun k => max (3+k) 2 + 1

theorem actualAdvances :
    firstFailureGrades = [5,5,6] ∧ earlyHeadGrades = [4,5,6] := by decide

theorem localizedProductGrades :
    2+4=6 ∧ 2+3=5 ∧ 3+3=6 ∧ 2+2=4 ∧ 2+5=7 := by decide

theorem rankOneSquareRelation (q g d u k : Int) (hd : d = q)
    (hs : d*d-d*g=k*u) : k*u=q*(q-g) := by
  subst d
  rw [Int.mul_sub]
  exact hs.symm

end RKCert.Research.ERK12.RankOneForwardCore
