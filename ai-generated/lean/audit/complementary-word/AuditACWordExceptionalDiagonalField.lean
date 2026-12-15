module

import RKCert.ReviewedNative.ACWordExceptionalDiagonalField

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
