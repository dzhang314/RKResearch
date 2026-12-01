module
public import Init

@[expose] public section

namespace ERK12.FiveHeadAffineCommonRootTiming

theorem clearedDeterminant (a b : Int) :
    (2*b-a)*b*(5*a-3*b) - (2*a-b)*a*(5*b-3*a) =
      6*(a-b)*(a-b)*(a-b) := by
  grind

theorem costCaps (j d : Nat) (hj : j ≤ 2) (hd : d ≤ 4) :
    2 + j + 1 + 6 ≤ 11 ∧ d + 1 + 6 ≤ 11 := by omega

theorem nextPureCost : 3 + 5 = 8 := by decide

theorem originalCut (r i k : Nat)
    (hr : r + 4 + 2 ≤ 19)
    (hi : i + 4 + 2 ≤ 19)
    (hm : min r i + 5 + 3 ≤ 19)
    (hk : k < 17) :
    min r i ≤ 11 ∧ max r i ≤ 13 ∧ k ≤ 16 := by omega

end ERK12.FiveHeadAffineCommonRootTiming
