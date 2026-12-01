module

public import Init

@[expose] public section

namespace RKResearch.ERK12.OmittedTailCosts

theorem true_grade_budget :
    2+9=11 ∧ 1+10=11 ∧ 19-2-1=16 := by decide

theorem literal_tail_indices (s q p r : Nat)
    (h : r=19) (hp : p+1=r) (hq : q+1=p) (hs : s+1=q) :
    s=16 ∧ q=17 ∧ p=18 := by omega

end RKResearch.ERK12.OmittedTailCosts
