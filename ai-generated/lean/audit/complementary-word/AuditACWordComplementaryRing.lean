module

import RKCert.ReviewedNative.NonsingularACWordStageFloor
import RKCert.ReviewedNative.ACWordComplementarySum

open RKResearch.Certified.Graded

/-- Previously certified parity floor under the very same field hypotheses. -/
private theorem order256_prior_z78 {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ 78) : 1353 ≤ s :=
  ho.zero_diagonal_stageFloor_field ha hz (by decide)

/-- Counting nonunit diagonals, not literal ring zeros. -/
private theorem order256_nonunit78 {R : Type*} [CommRing R] [Nontrivial R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular)
    (S : Finset (Fin s)) (units : ∀ i ∉ S, IsUnit (A i i)) (hz : S.card ≤ 78) : 3342 ≤ s :=
  ho.dirk_complementary_pair_floor_ring ha (by decide) S units hz

#check @HasACWordOrder.dirk_complementary_pair_floor_ring
#print axioms HasACWordOrder.of_fields_of_unit_diagonal_off
#print axioms HasACWordOrder.stageFloor_of_unit_diagonal_off
#print axioms HasACWordOrder.dirk_complementary_pair_floor_ring
#print axioms order256_prior_z78
#print axioms order256_nonunit78
