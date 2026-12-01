module

public import Init

@[expose] public section

namespace RKResearch.ERK12.LiteralR2OnePort

theorem true_product_costs :
    4+4=8 ∧ 3+8=11 ∧ 3+1=4 := by decide
theorem kernel_isotropic_count (n : Nat) (h : n-1 ≤ n/2) : n≤2 := by omega
theorem only_one_extra_raw (n : Nat) (hi : n≤2) (noPair : n≠2) : n≤1 := by omega
theorem remaining_f3_rank (r : Nat) (h0 : 2≤r) (h1 : r≤3) (h2 : r≠3) :
    r=2 := by omega
theorem port_coefficients_cancel : (2*6 - 6*4 + 4*3 : Int)=0 := by decide

end RKResearch.ERK12.LiteralR2OnePort
