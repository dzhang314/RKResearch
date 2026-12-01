module

public import Init

@[expose] public section

namespace RKResearch.ERK12.LocalizedSevenHeadRadau

theorem exact_phase_ranks :
    19-3 = 16 ∧ 16-2-7 = 7 ∧ 7-3 = 4 ∧ 6+1 = 7 := by decide

theorem genuine_cut_payments :
    3+8=11 ∧ 2+9=11 ∧ 9+2=11 ∧ 6+5=11 ∧ 3+2=5 := by decide

theorem true_protected_ordinals :
    16-2=14 ∧ 16-1=15 ∧ 16=16 := by decide

theorem physical_ordinals_before_omissions (rep skipped : Nat)
    (h : rep = 15+skipped) (h0 : skipped=0) : rep=15 := by omega

theorem raw_skip_does_not_exhaust_core (early later : Nat)
    (h : early+later≤2) (he : 1≤early) : later≤1 := by omega

theorem actual_left_support :
    14-1=13 ∧ 14-2=12 ∧ 14-3=11 ∧ 13-2=11 ∧ 13-3=10 := by decide

theorem successive_radau_moments (x a b : Int)
    (h1 : x-2*a+6*b=0) (h2 : 2*x-5*a+20*b=0) :
    a=8*b ∧ x=10*b := by omega

end RKResearch.ERK12.LocalizedSevenHeadRadau
