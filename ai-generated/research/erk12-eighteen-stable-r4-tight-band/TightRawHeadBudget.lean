module

public import Init

@[expose] public section

namespace RKResearch.ERK12TightRawHead

theorem localHeadDebit (labels rank : Nat)
    (hl : 4 ≤ labels) (hr : rank ≤ 2)
    (small : labels ≤ 8 → labels ≤ rank) : 9 ≤ labels := by omega

theorem squareClockBudget (k : Nat) (h : k ≤ 7) :
    ∃ a b c : Nat, a ≤ 3 ∧ b ≤ 3 ∧ c ≤ 1 ∧ k = a + b + c := by
  exact ⟨min k 3, min (k - 3) 3, k - 6, by omega, by omega, by omega, by omega⟩

theorem polynomialDegree (head fit alias carrier : Nat)
    (hf : fit ≤ 3) (ha : alias ≤ 7) (hd : carrier ≤ 1) (hh : head ≤ 5) :
    fit + head ≤ 8 ∧ alias + carrier ≤ 8 := by omega

theorem firstThreeInputs (p i : Nat) (hp : p ≤ 2) (hi : 1 ≤ i ∧ i ≤ 3) :
    p + i ≤ 5 ∧ 2 + i ≤ 5 := by omega

end RKResearch.ERK12TightRawHead

#print axioms RKResearch.ERK12TightRawHead.localHeadDebit
#print axioms RKResearch.ERK12TightRawHead.squareClockBudget
#print axioms RKResearch.ERK12TightRawHead.polynomialDegree
#print axioms RKResearch.ERK12TightRawHead.firstThreeInputs
