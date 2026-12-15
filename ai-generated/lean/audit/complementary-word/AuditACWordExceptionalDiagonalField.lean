module

import RKCert.ReviewedNative.ACWordExceptionalDiagonalField
import RKCert.ReviewedNative.ACWordComplementarySum

open RKResearch.Certified.Graded
open scoped BigOperators Matrix

private theorem order20_one_exception_nonnilpotent {R : Type*} [CommRing R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ho : HasACWordOrder 20 A b) (ha : A.IsLowerTriangular) (S : Finset (Fin s))
    (room : S.card ≤ 1) (live : ¬ IsNilpotent (∏ i ∈ Finset.univ \ S, A i i)) : 46 ≤ s :=
  ho.of_field_images_of_nonnilpotent_diagonal_off ha S (d:=1) (by simpa only [one_mul] using live)
    (fun _ _ _ _ order tri cap =>
      (show 46 ≤ localNullityCutFloor 20 1 by decide +kernel).trans
        (order.zero_diagonal_stageFloor_field tri (cap.trans room) (by decide)))

#check @HasACWordOrder.of_field_images_of_nonnilpotent_diagonal_off
#check @HasACWordOrder.stageFloor_of_nonnilpotent_diagonal_off
#print axioms RKCert.ReviewedNative.with_field_avoiding
#print axioms RKCert.ReviewedNative.with_nonnilpotent_field
#print axioms HasACWordOrder.of_field_images_of_nonnilpotent_diagonal_off
#print axioms HasACWordOrder.stageFloor_of_nonnilpotent_diagonal_off
#print axioms order20_one_exception_nonnilpotent

/-- Four complementary pairs debit the one possible zero only once per pair. -/
private theorem order20_one_exception_nonnilpotent_paired {R : Type*} [CommRing R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ho : HasACWordOrder 20 A b) (ha : A.IsLowerTriangular) (S : Finset (Fin s))
    (room : S.card ≤ 1) (live : ¬ IsNilpotent (∏ i ∈ Finset.univ \ S, A i i)) : 51 ≤ s :=
  ho.of_field_images_of_nonnilpotent_diagonal_off ha S (d:=1) (by simpa only [one_mul] using live)
    (fun _ _ _ _ order tri cap =>
      (show 51 ≤ (20-1)/2+2+((20/2-2)/2)*((20-1)/2+2-1) by decide +kernel).trans
        (order.dirk_complementary_pair_floor tri (by decide) (cap.trans room)))

#print axioms order20_one_exception_nonnilpotent_paired
