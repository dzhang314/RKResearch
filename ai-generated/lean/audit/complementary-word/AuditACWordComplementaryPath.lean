module

import RKCert.ReviewedNative.NonsingularACWordStageFloor
import RKCert.ReviewedNative.Chronological.ComplementaryPath
import RKCert.ReviewedNative.ComplementarySchurActual

open RKResearch.Certified.Graded Chronological

private def frontRuns : List DirkChargeMove :=
  ([(2,1),(2,1),(2,1),(2,2),(4,1),(2,1),(2,1),(2,1),(2,1)] : List (ℕ × ℕ)).flatMap
    (fun (f,p) => List.replicate f .front ++ List.replicate p .pair) ++ [.front,.front]

private def path : List DirkChargeMove :=
  frontRuns ++ List.replicate 31 .pair ++
    [1,2,3,1,2,2,2,2,2,2,3].flatMap (fun r => List.replicate r .rear ++ [.pair])

set_option maxRecDepth 4096 in
private theorem path_receipt : complementaryPathCredit 256 78 path 2 127 = some 3679 := by
  decide +kernel

private theorem order256_z78_mixed {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ 78) : 3808 ≤ s :=
  ho.dirk_stages_of_complementary_path ha (by decide) hz path_receipt

private theorem order256_nonunit78_mixed {R : Type*} [CommRing R] [Nontrivial R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular)
    (S : Finset (Fin s)) (units : ∀ i ∉ S, IsUnit (A i i)) (hz : S.card ≤ 78) : 3808 ≤ s :=
  ho.of_fields_of_unit_diagonal_off ha S units (fun _ _ _ _ h t z => order256_z78_mixed h t (z.trans hz))

#check @HasACWordOrder.dirk_stages_of_complementary_path
#print axioms path_receipt
#print axioms HasACWordOrder.dirk_stages_of_complementary_path
#print axioms order256_z78_mixed
#print axioms order256_nonunit78_mixed

-- The 96 moves above are the same; each of the 52 pairs gains 78−42 more.
set_option maxRecDepth 4096 in
private theorem square_path_receipt : complementaryPathCredit 256 42 path 2 127 = some 5551 := by
  decide +kernel

/-- This is a supplied principal-square budget, not a certified row-run estimate. -/
private theorem order256_square42_mixed {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular)
    (budget : ∀ t ≤ s, s ≤ 42 + volterraCutSquareRank A t) : 5680 ≤ s :=
  ho.dirk_stages_of_square_complementary_path ha (by decide) budget square_path_receipt

#check @HasACWordOrder.complementary_square_budget
#check @HasACWordOrder.complementary_two_grade_step_of_square_budget
#check @HasACWordOrder.dirk_stages_of_square_complementary_path
#print axioms square_path_receipt
#print axioms HasACWordOrder.complementary_square_budget
#print axioms HasACWordOrder.complementary_two_grade_step_of_square_budget
#print axioms HasACWordOrder.dirk_stages_of_square_complementary_path
#print axioms order256_square42_mixed

-- The original public checker still computes by the original two equations.
example (p z i j : ℕ) (extra : DirkChargeMove → ℕ → ℕ → Bool) :
    complementaryPathCreditWith p z extra [] i j =
      (if i = p/2 ∧ j = 1+p%2 then some 0 else none) := rfl

example (p z i j : ℕ) (extra : DirkChargeMove → ℕ → ℕ → Bool)
    (m : DirkChargeMove) (ms : List DirkChargeMove) :
    complementaryPathCreditWith p z extra (m::ms) i j =
      (if i+m.frontWidth ≤ p/2 ∧ 1+p%2+m.rearWidth ≤ j ∧
          (extra m i j || m.paid p z i j) = true then
        (complementaryPathCreditWith p z extra ms (i+m.frontWidth) (j-m.rearWidth)).map
          (fun g => g + m.credit z i j)
      else none) := rfl

-- Drop the written path's zero-credit final rear move (2 to 1).
-- This stops at (126,2); the last two front grades are still unspent.
private def squareSoloPrefix : List DirkChargeMove :=
  (List.replicate 5 [.front, .front, .pair]).flatten ++ [.front, .front] ++
    List.replicate 46 .pair ++ [.rear, .pair] ++
    (List.replicate 4 [.rear, .rear, .pair]).flatten ++ List.replicate 4 .rear

set_option maxRecDepth 4096 in
private theorem square_solo_prefix_receipt :
    complementaryPathCreditTo 256 42 (126,2) squareSoloPrefix 2 127 = some 5535 := by
  decide +kernel

/-- Two supplied actual budgets. The linked-run proof of either budget is
separate, as is any gain from a live terminal endpoint. -/
private theorem order256_square42_kernel39 {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular)
    (budget : ∀ t ≤ s, s ≤ 42 + volterraCutSquareRank A t)
    (kernel : Module.finrank K (volterra A).ker ≤ 39) : 5752 ≤ s :=
  ho.dirk_stages_of_square_complementary_prefix ha (by decide) budget
    (stop:=(126,2)) (finish:=88) (by decide) (by decide)
    (ho.forward_two_grade_step_of_kernel_budget (h:=126) (by decide) kernel)
    square_solo_prefix_receipt

#check @HasACWordOrder.forward_two_grade_step_of_kernel_budget
#check @HasACWordOrder.dirk_stages_of_square_complementary_prefix
#print axioms square_solo_prefix_receipt
#print axioms HasACWordOrder.forward_two_grade_step_of_kernel_budget
#print axioms HasACWordOrder.dirk_stages_of_square_complementary_prefix
#print axioms order256_square42_kernel39

/-- The linked run supplies both actual budgets for the existing 5,752 path. -/
private theorem order256_z78_linked40 {K : Type*} [Field K] {s a : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular)
    (cap : (zeroDiagonalSites A Finset.univ).card ≤ 78) (room : a+40 ≤ s)
    (zeros : ∀ i : Fin s, a ≤ i.val → i.val < a+40 → A i i = 0)
    (links : ∀ i j : Fin s, a ≤ i.val → j.val = i.val+1 → j.val < a+40 →
      volterra A (Reverse.coordinate i) j ≠ 0) : 5752 ≤ s := by
  obtain ⟨square, solo⟩ := volterra_linked_run_budgets ha room zeros links
  exact order256_square42_kernel39 ho ha
    (fun t ht => (square t ht).trans (Nat.add_le_add_right (Nat.sub_le_sub_right cap 36) _))
    (solo.trans (Nat.sub_le_sub_right cap 39))

#check @order256_z78_linked40
#print axioms order256_z78_linked40

/-- Selected links and two-link sources supply the existing path's budgets. -/
private theorem order256_z78_selected_links {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular) (E T : Finset (Fin s))
    (cap : (zeroDiagonalSites A Finset.univ).card ≤ 78) (edges : 39 ≤ E.card) (chains : 38 ≤ T.card)
    (links : ∀ i ∈ E, ∃ j : Fin s, j.val = i.val+1 ∧ A i i = 0 ∧ A j j = 0 ∧
      volterra A (Reverse.coordinate i) j ≠ 0)
    (triples : ∀ i ∈ T, i ∈ E ∧ ∃ j ∈ E, j.val = i.val+1) : 5752 ≤ s := by
  obtain ⟨square, solo⟩ := volterra_selected_link_budgets ha E T links triples
  refine order256_square42_kernel39 ho ha ?_
    (solo.trans ((Nat.sub_le_sub_right cap _).trans (Nat.sub_le_sub_left edges 78)))
  intro t ht
  obtain ⟨small, paid⟩ := square t ht
  have kept := Nat.le_sub_of_add_le ((Nat.add_le_add_left small 36).trans chains)
  exact paid.trans (Nat.add_le_add_right ((Nat.sub_le_sub_right cap _).trans (Nat.sub_le_sub_left kept 78)) _)

#check @order256_z78_selected_links
#print axioms order256_z78_selected_links

/-- Effective links in the filtered zero order supply the same
rank-conditional 5,752 path, including when the zero sites are
separated by implicit stages. -/
private theorem order256_z78_effective_links {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular) :
    let M := Matrix.diagonal (nodes A)*A-A*Matrix.diagonal (nodes A)-A*A
    ∀ {n : ℕ} (e : Fin n ≃o SchurZero M) (links pairs : Finset (Fin n)),
    (∀ i ∈ links, ∃ j : Fin n, j.val=i.val+1 ∧ effectiveZeroSchurLink M (e i) (e j)≠0) →
    (∀ i ∈ pairs, i∈links ∧ ∃ j∈links, j.val=i.val+1) →
    (zeroDiagonalSites A Finset.univ).card≤78 → 39≤links.card → 38≤pairs.card → 5752≤s := by
  intro M n e links pairs first second cap edges chains
  obtain ⟨square,solo⟩ := volterra_effective_zero_links_39_42 A ha e links pairs first second cap edges chains
  exact order256_square42_kernel39 ho ha square solo

#check @order256_z78_effective_links
#print axioms order256_z78_effective_links
