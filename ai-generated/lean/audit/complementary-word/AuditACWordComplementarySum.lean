module

import RKCert.ReviewedNative.ACWordComplementarySum

open RKResearch.Certified.Graded

#check @HasACWordOrder.dirk_stage_lower_of_disjoint_charges
#check @HasACWordOrder.dirk_complementary_stage_sum
#check @HasACWordOrder.dirk_complementary_pair_floor

/-- A fixed opposite-order schedule only, without the grid calculation. -/
private theorem order256_z78 {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ 78) : 3342 ≤ s :=
  ho.dirk_complementary_pair_floor ha (by decide) hz

private theorem order255_z78 {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasACWordOrder 255 A b) (ha : A.IsLowerTriangular)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ 78) : 3291 ≤ s :=
  ho.dirk_complementary_pair_floor ha (by decide) hz

#print axioms Chronological.sum_interval_gains_le
#print axioms HasACWordOrder.dirk_stage_lower_of_disjoint_charges
#print axioms HasACWordOrder.dirk_complementary_stage_sum
#print axioms HasACWordOrder.dirk_complementary_pair_floor
#print axioms order256_z78
#print axioms order255_z78
