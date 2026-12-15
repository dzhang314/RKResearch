module

import RKCert.ReviewedNative.Chronological.ForkZeroRow

open RKResearch.Certified.Graded Chronological

private def endpointPath : List DirkChargeMove :=
  [.front,.front,.front,.pair] ++
    (List.replicate 10 [.front,.front,.pair]).flatten ++ [.front] ++ List.replicate 28 .pair ++
    [0,2,2,4,0,2,2,3,1,2,2,2].flatMap (fun n => List.replicate n .rear ++ [.pair]) ++ [.rear,.rear]

set_option maxRecDepth 4096 in
private theorem endpointReceipt :
    endpointComplementaryPathCredit 256 78 endpointPath 2 127 = some 3699 := by
  decide +kernel

private theorem order256_z78_endpoint_block {K : Type*} [Field K] {s : ℕ} [NeZero s]
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ 78) (first : A 0 0 = 0)
    (block : ∀ i : Fin s, A i i = 0 → nodes A i = 0 → ∀ j, j ≤ i → nodes A j = 0) :
    3828 ≤ s := by
  apply ho.dirk_stages_of_endpoint_complementary_path ha (by decide) hz _ block endpointReceipt
  intro i
  rcases lt_or_eq_of_le (Fin.zero_le i) with hi | hi
  · exact ha hi
  · rwa [← hi]

private theorem order256_nonunit78_endpoint_block {R : Type*} [CommRing R] [Nontrivial R]
    {s : ℕ} [NeZero s] {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular)
    (S : Finset (Fin s)) (units : ∀ i ∉ S, IsUnit (A i i)) (hz : S.card ≤ 78)
    (first : ∀ j, A 0 j = 0) {cut : ℕ}
    (initial : ∀ i : Fin s, i.val < cut → nodes A i = 0)
    (later : ∀ i : Fin s, cut ≤ i.val → IsUnit (A i i) ∨ IsUnit (nodes A i)) :
    3828 ≤ s :=
  ho.dirk_stages_of_endpoint_complementary_path_ring ha (by decide) S units hz first initial later
    endpointReceipt

#check @HasACWordOrder.dirk_stages_of_endpoint_complementary_path
#print axioms endpointReceipt
#print axioms HasACWordOrder.dirk_stages_of_endpoint_complementary_path
#print axioms order256_z78_endpoint_block
#check @HasACWordOrder.dirk_stages_of_endpoint_complementary_path_ring
#print axioms HasACWordOrder.dirk_stages_of_endpoint_complementary_path_ring
#print axioms order256_nonunit78_endpoint_block

set_option maxRecDepth 4096 in
private theorem endpointTailReceipt :
    endpointTailComplementaryPathCredit 256 78 104 105 endpointPath 2 127 = some 3699 := by
  decide +kernel

private theorem order256_z78_endpoint_tail {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ 78)
    (forward : ForwardEndpointTailCap A 104) (reverse : ReverseEndpointTailCap A 105) :
    3828 ≤ s :=
  ho.dirk_stages_of_endpoint_tail_complementary_path ha (by decide) hz forward reverse
    endpointTailReceipt

#check @HasACWordOrder.dirk_stages_of_endpoint_tail_complementary_path
#print axioms endpointTailReceipt
#print axioms HasACWordOrder.dirk_stages_of_endpoint_tail_complementary_path
#print axioms order256_z78_endpoint_tail

private theorem order256_nonunit78_endpoint_tail {R : Type*} [CommRing R] [Nontrivial R]
    {s : ℕ} {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular)
    (S : Finset (Fin s)) (units : ∀ i ∉ S, IsUnit (A i i)) (hz : S.card ≤ 78)
    (forward : ∀ i : Fin s, ¬ IsUnit (A i i) → ¬ IsUnit (nodes A i - 1) →
      (endpointTailClockValues (reflectedClock A) (i < ·)).card ≤ 104)
    (reverse : ∀ i : Fin s, ¬ IsUnit (A i i) → ¬ IsUnit (nodes A i) →
      (endpointTailClockValues (nodes A) (· < i)).card ≤ 105) :
    3828 ≤ s :=
  ho.dirk_stages_of_endpoint_tail_complementary_path_ring ha (by decide) S units hz
    forward reverse endpointTailReceipt

#check @HasACWordOrder.dirk_stages_of_endpoint_tail_complementary_path_ring
#print axioms HasACWordOrder.dirk_stages_of_endpoint_tail_complementary_path_ring
#print axioms order256_nonunit78_endpoint_tail


private theorem order256_z78_zero_first_row_fork {K : Type*} [Field K] {s : ℕ} [NeZero s]
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasACWordOrder 256 A b) (fork : HasACWordForkOrder 196 A b)
    (ha : A.IsLowerTriangular) (hz : (zeroDiagonalSites A Finset.univ).card ≤ 78)
    (first : ∀ j, A 0 j = 0) :
    3828 ≤ s :=
  ho.dirk_stages_of_fork_complementary_path fork ha (by decide) hz first (by decide)
    endpointTailReceipt

private theorem order256_nonunit78_zero_first_row_fork {R : Type*} [CommRing R] [Nontrivial R]
    {s : ℕ} [NeZero s] {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ho : HasACWordOrder 256 A b) (fork : HasACWordForkOrder 196 A b)
    (ha : A.IsLowerTriangular) (S : Finset (Fin s))
    (units : ∀ i ∉ S, IsUnit (A i i)) (hz : S.card ≤ 78) (first : ∀ j, A 0 j = 0) :
    3828 ≤ s :=
  ho.dirk_stages_of_fork_complementary_path_ring fork ha (by decide) S units hz (Or.inl first)
    (by decide) endpointTailReceipt

private theorem order256_nonunit78_C2_fork {R : Type*} [CommRing R] [Nontrivial R]
    {s : ℕ} [NeZero s] {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ho : HasACWordOrder 256 A b) (fork : HasACWordForkOrder 196 A b)
    (ha : A.IsLowerTriangular) (S : Finset (Fin s))
    (units : ∀ i ∉ S, IsUnit (A i i)) (hz : S.card ≤ 78) (c2 : RKResearch.monomialStageDefect A 1 = 0) :
    3828 ≤ s :=
  ho.dirk_stages_of_fork_complementary_path_ring fork ha (by decide) S units hz (Or.inr c2)
    (by decide) endpointTailReceipt

#check @HasACWordOrder.complementary_two_grade_step_of_reverse_zero_first_row_fork
#check @HasACWordOrder.dirk_stages_of_fork_complementary_path
#check @HasACWordOrder.dirk_stages_of_fork_complementary_path_ring
#print axioms HasACWordOrder.complementary_zero_sites_of_reverse_zero_first_row_fork
#print axioms HasACWordOrder.dirk_stages_of_fork_complementary_path
#print axioms HasACWordOrder.dirk_stages_of_fork_complementary_path_ring
#print axioms order256_z78_zero_first_row_fork
#print axioms order256_nonunit78_zero_first_row_fork
#print axioms order256_nonunit78_C2_fork

private theorem order256_z78_zero_row_fork {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} {o : Fin s}
    (ho : HasACWordOrder 256 A b) (fork : HasACWordForkOrder 196 A b)
    (ha : A.IsLowerTriangular) (hz : (zeroDiagonalSites A Finset.univ).card ≤ 78)
    (zeroRow : ∀ j, A o j = 0) :
    3828 ≤ s :=
  ho.dirk_stages_of_fork_complementary_path_of_zero_row fork ha (by decide) hz zeroRow
    (by decide) endpointTailReceipt

private theorem order256_nonunit78_zero_row_fork {R : Type*} [CommRing R] [Nontrivial R]
    {s : ℕ} {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R} {o : Fin s}
    (ho : HasACWordOrder 256 A b) (fork : HasACWordForkOrder 196 A b)
    (ha : A.IsLowerTriangular) (S : Finset (Fin s))
    (units : ∀ i ∉ S, IsUnit (A i i)) (hz : S.card ≤ 78) (zeroRow : ∀ j, A o j = 0) :
    3828 ≤ s :=
  ho.dirk_stages_of_fork_complementary_path_of_zero_row_ring fork ha (by decide) S units hz
    zeroRow (by decide) endpointTailReceipt

#check @HasACWordOrder.dirk_stages_of_fork_complementary_path_of_zero_row
#check @HasACWordOrder.dirk_stages_of_fork_complementary_path_of_zero_row_ring
#print axioms HasACWordOrder.dirk_stages_of_fork_complementary_path_of_zero_row
#print axioms HasACWordOrder.dirk_stages_of_fork_complementary_path_of_zero_row_ring
#print axioms order256_z78_zero_row_fork
#print axioms order256_nonunit78_zero_row_fork
