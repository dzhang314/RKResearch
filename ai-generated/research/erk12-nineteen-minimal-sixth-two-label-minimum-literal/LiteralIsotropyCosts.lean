module

public import Init

@[expose] public section

namespace RKResearch.ERK12.LiteralIsotropyCosts

theorem supported_hyperplane_is_a_pair (n : Nat)
    (h₂ : 2 ≤ n) (hi : n-1 ≤ n/2) : n=2 := by omega

theorem original_product_and_repair_costs :
    2+9=11 ∧ 1+10=11 ∧ 5+5=10 ∧
      6-2=4 ∧ 19-1=18 := by decide

end RKResearch.ERK12.LiteralIsotropyCosts
