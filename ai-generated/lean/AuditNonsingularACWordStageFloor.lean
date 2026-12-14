module

import RKCert.ReviewedNative.NonsingularACWordStageFloor

open RKResearch RKResearch.Certified.Graded
open scoped Matrix

example {R : Type*} [CommRing R] [Nontrivial R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (h : HasACWordOrder 8 A b) (ha : A.IsLowerTriangular)
    (hu : ∀ i, IsUnit (A i i)) : 10 ≤ s :=
  h.nonsingular_order_eight_stages ha hu

example {R : Type*} [CommRing R] [Nontrivial R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (h : HasACWordOrder 9 A b) (ha : A.IsLowerTriangular)
    (hu : ∀ i, IsUnit (A i i)) : 13 ≤ s :=
  h.nonsingular_order_nine_stages ha hu

example {R : Type*} [CommRing R] [Nontrivial R] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (h : HasOrder p A b) (ha : A.IsLowerTriangular)
    (hu : ∀ i, IsUnit (A i i)) (hp : 0 < p) : nonsingularStageFloor p ≤ s :=
  h.nonsingular_stageFloor ha hu hp

#print axioms HasACWordOrder.nonsingular_order_eight_stages
#print axioms HasACWordOrder.nonsingular_order_nine_stages
#print axioms HasOrder.nonsingular_stageFloor

example : localNullityCutFloor 256 16 = 6344 := by decide

example {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (h : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular)
    (budget : (zeroDiagonalSites A Finset.univ).card ≤ 16) : 6344 ≤ s := by
  have cost := h.zero_diagonal_stageFloor_field ha budget (by decide)
  simpa only [show localNullityCutFloor 256 16 = 6344 by decide] using cost

#print axioms HasACWordOrder.zero_diagonal_stageFloor_field
#print axioms HasACWordOrder.stageFloor_of_unit_diagonal_off
