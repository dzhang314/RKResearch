module

import RKCert.ReviewedNative.ComplementaryCut

open RKResearch.Certified.Graded Module

private theorem run40_budgets {K : Type*} [Field K] {s a : ℕ}
    {A : Matrix (Fin s) (Fin s) K}
    (ha : A.IsLowerTriangular) (room : a+40 ≤ s)
    (cap : (zeroDiagonalSites A Finset.univ).card ≤ 78)
    (zeros : ∀ i : Fin s, a ≤ i.val → i.val < a+40 → A i i = 0)
    (links : ∀ i j : Fin s, a ≤ i.val → j.val = i.val+1 → j.val < a+40 →
      volterra A (Reverse.coordinate i) j ≠ 0) :
    (∀ t ≤ s, s ≤ 42 + volterraCutSquareRank A t) ∧ finrank K (volterra A).ker ≤ 39 := by
  obtain ⟨square, solo⟩ := volterra_linked_run_budgets ha room zeros links
  exact ⟨fun t ht => (square t ht).trans (Nat.add_le_add_right (Nat.sub_le_sub_right cap 36) _),
    solo.trans (Nat.sub_le_sub_right cap 39)⟩

#check @volterra_linked_run_budgets
#print axioms volterra_linked_run_budgets
#print axioms run40_budgets
