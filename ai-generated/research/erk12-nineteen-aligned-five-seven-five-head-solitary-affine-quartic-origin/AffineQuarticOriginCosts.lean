module
public import Init

@[expose] public section

namespace ERK12.FiveHeadAffineQuarticOrigin

theorem constantFactors (r l : Nat) (hr : 4 + r ≤ 4) (hl : 4 + l ≤ 4) :
    r = 0 ∧ l = 0 := by omega

theorem exactWidth (n u v : Nat) (hn : 14 ≤ n) (hu : 2 ≤ u) (hv : 3 ≤ v)
    (cap : n + u + v ≤ 19) :
    n = 14 ∧ u = 2 ∧ v = 3 := by omega

theorem maskAndMomentCosts :
    4 + 7 = 11 ∧ 4 + 8 = 12 ∧ 4 + 1 = 5 ∧ 5 + 1 = 6 ∧
      14 + 3 = 17 ∧ 5 + 6 = 11 := by decide

end ERK12.FiveHeadAffineQuarticOrigin
