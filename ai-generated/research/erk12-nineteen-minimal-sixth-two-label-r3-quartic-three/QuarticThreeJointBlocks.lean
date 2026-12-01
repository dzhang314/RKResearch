module

public import Init

@[expose] public section

namespace RKResearch.ERK12.QuarticThreeJointBlocks

theorem true_payments :
    2+2=4 ∧ 3+3=6 ∧ 3+5=8 ∧ 3+8=11 ∧ 5+6=11 ∧ 7+4=11 := by decide
theorem true_low_mark_payment :
    3+1=4 ∧ 3+2=5 ∧ 4+1=5 ∧ 5+1=6 := by decide
theorem current_mark_polynomial_degree (d : Nat) (h : d≤2) :
    d+1≤3 := by omega
theorem extra_core_clock_leaves_a_label (n : Nat) (h : 5≤n) :
    1≤n-1 := by omega
theorem fit_roots (d n : Nat) (hdeg : d≤7) (h : 7≤n) :
    d<n+1 := by omega
theorem at_most_one_core_pool (n : Nat) (h : 10≤n) :
    9≤n-1 := by omega

end RKResearch.ERK12.QuarticThreeJointBlocks
