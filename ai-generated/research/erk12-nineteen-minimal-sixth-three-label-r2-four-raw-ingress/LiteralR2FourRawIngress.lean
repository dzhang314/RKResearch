module

public import Init

@[expose] public section

namespace RKResearch.ERK12.LiteralR2FourRawIngress

theorem actual_input_ranks : 4+2=6 ∧ 5-2=3 ∧ 3+1=4 := by decide
theorem paid_cubic_primitive : 3+1=4 ∧ 3+8=11 ∧ 2+2=4 := by decide
theorem opening_locations (j : Nat) (hj : 4<j) (hk : j<7) :
    j=5 ∨ j=6 := by omega
theorem first_four_kernel (r k : Nat) (h : r+k=6) (hr : r=4) : k=2 := by omega
theorem first_five_kernel (r k : Nat) (h : r+k=6) (hr : r=5) : k=1 := by omega
theorem scaled_geometric_failure : (8 - 9 : Int) = -1 := by decide

end RKResearch.ERK12.LiteralR2FourRawIngress
