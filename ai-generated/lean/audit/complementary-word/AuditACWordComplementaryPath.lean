module

import RKCert.ReviewedNative.NonsingularACWordStageFloor
import RKCert.ReviewedNative.Chronological.ComplementaryPath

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
