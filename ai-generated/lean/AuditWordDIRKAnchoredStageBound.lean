module

import RKCert.ReviewedNative.DIRKAnchoredWindowStageBound

open RKResearch RKResearch.Certified.Graded RKResearch.Certified.Graded.Chronological

private theorem size28 : dirkWindowWeight (28+1) + 14 = 38 := by decide
private theorem size30 : dirkWindowWeight (30+1) + 14 = 42 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem size256 : dirkWindowWeight (256+1) + 14 = 874 := by decide

example {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} (ha : A.IsLowerTriangular) :
    (HasACWordOrder 28 A b → 38 ≤ s) ∧ (HasACWordOrder 30 A b → 42 ≤ s) :=
  ⟨fun h => size28 ▸ h.dirk_shifted_window_weight_add_fourteen_field ha (by decide),
   fun h => size30 ▸ h.dirk_shifted_window_weight_add_fourteen_field ha (by decide)⟩

example {R : Type*} [CommRing R] [Nontrivial R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (h : HasACWordOrder 256 A b) (ha : A.IsLowerTriangular) : 874 ≤ s :=
  size256 ▸ h.dirk_shifted_window_weight_add_fourteen_ring ha (by decide)

#print axioms HasACWordOrder.dirk_shifted_window_weight_add_fourteen_field
#print axioms HasACWordOrder.dirk_shifted_window_weight_add_fourteen_ring
