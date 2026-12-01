module

public import Init

@[expose] public section

namespace RKResearch.ERK12.LocalizedRankFour

theorem genuine_payments :
    2+3=5 ∧ 2+2=4 ∧ 2+5=7 ∧ 3+7≤11 ∧ 5+6=11 := by decide

theorem consecutive_mark_fits (current : Nat) (h : current≤2) :
    current+1≤3 ∧ current+1<4 := by omega

theorem nonzero_initial_polynomial_cannot_fit (initial : Nat) :
    ¬ (initial+3≤2) := by omega

theorem exact_inventory (head quiet : Nat)
    (hh : 8≤head) (hq : 7≤quiet) (ht : 1+head+quiet=16) :
    head=8 ∧ quiet=7 := by omega

end RKResearch.ERK12.LocalizedRankFour
