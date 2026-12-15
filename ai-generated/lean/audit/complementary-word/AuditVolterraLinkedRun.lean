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

#check @volterra_selected_link_budgets
#print axioms volterra_selected_link_budgets

private theorem selected_caps42_39 {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} (ha : A.IsLowerTriangular) (E T : Finset (Fin s))
    (cap : (zeroDiagonalSites A Finset.univ).card ≤ 78) (edges : 39 ≤ E.card) (chains : 38 ≤ T.card)
    (links : ∀ i ∈ E, ∃ j : Fin s, j.val = i.val+1 ∧ A i i = 0 ∧ A j j = 0 ∧
      volterra A (Reverse.coordinate i) j ≠ 0)
    (triples : ∀ i ∈ T, i ∈ E ∧ ∃ j ∈ E, j.val = i.val+1) :
    (∀ t ≤ s, s ≤ 42 + volterraCutSquareRank A t) ∧ finrank K (volterra A).ker ≤ 39 := by
  obtain ⟨square, solo⟩ := volterra_selected_link_budgets ha E T links triples
  refine ⟨fun t ht => ?_, solo.trans ((Nat.sub_le_sub_right cap _).trans (Nat.sub_le_sub_left edges 78))⟩
  obtain ⟨small, paid⟩ := square t ht
  have kept := Nat.le_sub_of_add_le ((Nat.add_le_add_left small 36).trans chains)
  exact paid.trans (Nat.add_le_add_right ((Nat.sub_le_sub_right cap _).trans (Nat.sub_le_sub_left kept 78)) _)

#print axioms selected_caps42_39
