module

public import Init

@[expose] public section

namespace RKResearch.ERK12OnePureGhost

theorem backwardGrowthBudget (e7 l4 : Nat) (hlo : 14 ≤ e7)
    (hl4 : 3 ≤ l4) (hpay : e7 + l4 ≤ 18) (hnot : e7 ≠ 14) :
    e7 = 15 ∧ l4 = 3 := by omega

theorem truePureRank (f7 intersection : Nat) (h : 9 ≤ f7)
    (hi : intersection ≤ 1) (hcap : 7 + f7 ≤ 15 + intersection) :
    f7 = 9 := by omega

theorem livingSeats (m d scores : Nat) (hm : m ≤ 15)
    (hd : 4 ≤ d) (hs : 7 ≤ scores) (hl : 2*d + scores ≤ m) :
    m = 15 ∧ d = 4 ∧ scores = 7 := by omega

theorem localDebit (headOffCore : Nat) (h : 2 ≤ headOffCore)
    (debit : headOffCore ≤ 8 → 1 + headOffCore ≤ 2) :
    9 ≤ headOffCore := by omega

theorem localMomentCap (off : Nat) (h : off ≤ 8) : off + 1 ≤ 9 := by omega

end RKResearch.ERK12OnePureGhost

#print axioms RKResearch.ERK12OnePureGhost.backwardGrowthBudget
#print axioms RKResearch.ERK12OnePureGhost.truePureRank
#print axioms RKResearch.ERK12OnePureGhost.livingSeats
#print axioms RKResearch.ERK12OnePureGhost.localDebit
#print axioms RKResearch.ERK12OnePureGhost.localMomentCap
