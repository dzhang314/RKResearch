module

public import Init

@[expose] public section

namespace RKResearch.ERK12.CyclicQuadraticHead

theorem actual_costs :
    2+3=5 ∧ 2+2=4 ∧ 2+5=7 ∧ 3+7≤11 ∧ 3+2+6=11 ∧
      7+4=11 ∧ 4+1=5 ∧ 5+1=6 := by decide

theorem nine_labels_exceed_fit (p q n : Nat)
    (hp : p≤3) (hq : q≤5) (hn : 9≤n) :
    p+q<n := by omega

theorem one_escape_dimensions :
    19-5=14 ∧ 8+1+6=15 ∧ 17-4=13 := by decide

theorem marks_for_pool :
    3+4=7 ∧ 7+2=9 := by decide

end RKResearch.ERK12.CyclicQuadraticHead
