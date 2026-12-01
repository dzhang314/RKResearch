module

public import Init

@[expose] public section

namespace RKResearch.ERK12.ZeroLivingScalarAdaptation

theorem first_unit_refund (r m k : Int) :
    (15-m)-1-(5-r-(m-k))=9+r-k := by omega

theorem first_unit_enough (r k : Nat) (hk : k≤2) :
    6+r≤9+r-k := by omega

theorem later_unit_refund (r m i : Int) (hi : i=13-m) :
    (i-1)-(5-r-m)-1=6+r := by omega

theorem exhaustion_retains_early_origin (r m i : Nat)
    (hr : 2≤r) (hm : m≤5-r) (hi : i=13-m) : 10≤i ∧ i≤13 :=
  by omega

theorem exact_genuine_costs :
    3+8=11 ∧ 2+9=11 ∧ 5+6=11 ∧ 9+2=11 ∧ 4+1=5 := by decide

theorem zero_marked_retains_two : 2+1=3 ∧ 3<4 := by decide

end RKResearch.ERK12.ZeroLivingScalarAdaptation
