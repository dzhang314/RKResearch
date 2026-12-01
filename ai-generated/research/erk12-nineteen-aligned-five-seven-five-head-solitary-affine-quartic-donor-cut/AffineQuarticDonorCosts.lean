module
public import Init

@[expose] public section

namespace ERK12.FiveHeadAffineQuarticDonor

theorem rationalDecay (n d : Nat) (h : d + 14 ≤ n) :
    d + 1 + 17 ≤ n + 4 := by omega

theorem fullCensus (physical active quiet : Nat)
    (ht : physical = 19) (h : active + 2 + quiet = physical)
    (ha : 14 ≤ active) (hq : 3 ≤ quiet) :
    active = 14 ∧ quiet = 3 := by omega

theorem honestIndex (i early : Nat) (h : i = early + 4)
    (first : 4 ≤ early) (last : early ≤ 9) (notMin : i ≠ 8) :
    9 ≤ i ∧ i ≤ 13 := by omega

theorem orderCappedPayments :
    4 + 1 + 1 = 6 ∧ 3 + 3 + 5 = 11 ∧ 2 + 7 = 9 ∧
      4 + 2 + 7 = 13 := by decide

end ERK12.FiveHeadAffineQuarticDonor
