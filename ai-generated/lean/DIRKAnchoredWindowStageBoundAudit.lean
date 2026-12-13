module

import RKCert.ReviewedNative.DIRKAnchoredWindowStageBound
import RKCert.ReviewedNative.DIRKWindowStageBound

open RKResearch RKResearch.Certified.Graded.Chronological

#check @HasOrder.dirk_shifted_window_weight_add_fourteen_field
#check @HasOrder.dirk_shifted_window_weight_add_fourteen_ring
#check @HasOrder.dirk_window_weight_add_sixteen_field
#check @HasOrder.dirk_window_weight_add_sixteen_ring

private theorem size28 : dirkWindowWeight (28+1) + 14 = 38 := by decide
private theorem size30 : dirkWindowWeight (30+1) + 14 = 42 := by decide
private theorem size70 : dirkWindowWeight (70+1) + 14 = 124 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem size256 : dirkWindowWeight (256+1) + 14 = 874 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem old_size256 : dirkWindowWeight 256 + 16 = 871 := by decide

private theorem field_endpoints {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} (ha : A.IsLowerTriangular) :
    (HasOrder 28 A b → 38 ≤ s) ∧ (HasOrder 30 A b → 42 ≤ s) ∧
    (HasOrder 70 A b → 124 ≤ s) ∧ (HasOrder 256 A b → 874 ≤ s) := by
  exact ⟨fun h => size28 ▸ h.dirk_shifted_window_weight_add_fourteen_field ha (by decide),
    fun h => size30 ▸ h.dirk_shifted_window_weight_add_fourteen_field ha (by decide),
    fun h => size70 ▸ h.dirk_shifted_window_weight_add_fourteen_field ha (by decide),
    fun h => size256 ▸ h.dirk_shifted_window_weight_add_fourteen_field ha (by decide)⟩

private theorem ring_endpoints {R : Type*} [CommRing R] [Nontrivial R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R} (ha : A.IsLowerTriangular) :
    (HasOrder 28 A b → 38 ≤ s) ∧ (HasOrder 30 A b → 42 ≤ s) ∧
    (HasOrder 70 A b → 124 ≤ s) ∧ (HasOrder 256 A b → 874 ≤ s) ∧
    (HasOrder 256 A b → 871 ≤ s) := by
  exact ⟨fun h => size28 ▸ h.dirk_shifted_window_weight_add_fourteen_ring ha (by decide),
    fun h => size30 ▸ h.dirk_shifted_window_weight_add_fourteen_ring ha (by decide),
    fun h => size70 ▸ h.dirk_shifted_window_weight_add_fourteen_ring ha (by decide),
    fun h => size256 ▸ h.dirk_shifted_window_weight_add_fourteen_ring ha (by decide),
    fun h => old_size256 ▸ h.dirk_window_weight_add_sixteen_ring ha (by decide)⟩

#print axioms HasOrder.dirk_shifted_window_weight_add_fourteen_field
#print axioms HasOrder.dirk_shifted_window_weight_add_fourteen_ring
#print axioms field_endpoints
#print axioms ring_endpoints
