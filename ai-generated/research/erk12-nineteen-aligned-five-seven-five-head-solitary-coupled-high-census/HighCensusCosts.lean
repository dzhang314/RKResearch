module
public import Init

@[expose] public section

namespace ERK12.FiveHeadCoupledHighCensus

theorem auxiliaryRoomDimensions :
    11 + 9 - 8 = 12 ∧ 11 + 9 - 7 = 13 := by decide

theorem numeratorCaps (n d : Nat) :
    (d + 14 ≤ n → d + 18 ≤ n + 4) ∧
    (d + 13 ≤ n → d + 2 + 14 ≤ n + 3) ∧
    (d + 14 ≤ n → d + 4 + 14 ≤ n + 4) := by omega

theorem saturatedPhysicalBudget (head hon raw : Nat)
    (sum : head + hon + raw = 19)
    (hh : 14 ≤ head) (ho : 3 ≤ hon) (hr : 2 ≤ raw) :
    head = 14 ∧ hon = 3 ∧ raw = 2 := by omega

theorem livingDoubleLeavesThirteen (labels : Nat)
    (live : labels + 1 = 14) : labels = 13 := by omega

theorem trueGrades :
    3 + 3 + 5 = 11 ∧ 4 + 6 = 10 ∧ 2 + 7 = 9 ∧
    4 + 5 = 9 ∧ 1 + 7 = 8 ∧ 3 + 5 = 8 := by decide

theorem cut (i early : Nat)
    (hi : i = early + 4) (lower : 4 ≤ early)
    (upper : early ≤ 9) : 8 ≤ i ∧ i ≤ 13 := by omega

theorem twoEarlierExceptionalPeers (n : Nat)
    (hn : n + 1 ≤ 8) : n + 2 ≤ 9 := by omega

end ERK12.FiveHeadCoupledHighCensus
