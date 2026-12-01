module

public import Init

@[expose] public section

namespace RKResearch.ERK12.CyclicMaskCosts

theorem actual_mask_and_fit_costs :
    2+2=4 ∧ 2+3=5 ∧ 2+5=7 ∧ 3+7≤11 ∧
      5+6=11 ∧ 2+3+6=11 ∧ 7+4=11 := by decide

theorem actual_square_costs :
    3+3=6 ∧ 4+1=5 ∧ 5<6 ∧ 2+2+1≤5 := by decide

theorem affine_pole_caps
    (p q l f n : Nat)
    (hp : p≤3) (hq : q≤5) (hl : l≤1) (hf : f≤7) (hn : 9≤n) :
    p+q<n ∧ l+f<n ∧ l+2≤3 := by omega

end RKResearch.ERK12.CyclicMaskCosts
