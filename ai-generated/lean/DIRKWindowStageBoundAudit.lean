module

import RKCert.ReviewedNative.DIRKWindowStageBound

open RKResearch RKResearch.Certified.Graded.Chronological

#check @HasOrder.dirk_window_weight_add_sixteen_field
#check @HasOrder.dirk_window_weight_add_sixteen_ring

private theorem size29 : dirkWindowWeight 29 + 16 = 40 := by decide
private theorem size30 : dirkWindowWeight 30 + 16 = 41 := by decide
private theorem size31 : dirkWindowWeight 31 + 16 = 44 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem size256 : dirkWindowWeight 256 + 16 = 871 := by decide

private theorem field_endpoints {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} (ha : A.IsLowerTriangular) :
    (HasOrder 29 A b → 40 ≤ s) ∧ (HasOrder 30 A b → 41 ≤ s) ∧
    (HasOrder 31 A b → 44 ≤ s) ∧ (HasOrder 256 A b → 871 ≤ s) := by
  exact ⟨fun h => size29 ▸ h.dirk_window_weight_add_sixteen_field ha (by decide),
    fun h => size30 ▸ h.dirk_window_weight_add_sixteen_field ha (by decide),
    fun h => size31 ▸ h.dirk_window_weight_add_sixteen_field ha (by decide),
    fun h => size256 ▸ h.dirk_window_weight_add_sixteen_field ha (by decide)⟩

private theorem ring_endpoints {R : Type*} [CommRing R] [Nontrivial R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R} (ha : A.IsLowerTriangular) :
    (HasOrder 29 A b → 40 ≤ s) ∧ (HasOrder 30 A b → 41 ≤ s) ∧
    (HasOrder 31 A b → 44 ≤ s) ∧ (HasOrder 256 A b → 871 ≤ s) := by
  exact ⟨fun h => size29 ▸ h.dirk_window_weight_add_sixteen_ring ha (by decide),
    fun h => size30 ▸ h.dirk_window_weight_add_sixteen_ring ha (by decide),
    fun h => size31 ▸ h.dirk_window_weight_add_sixteen_ring ha (by decide),
    fun h => size256 ▸ h.dirk_window_weight_add_sixteen_ring ha (by decide)⟩

#print axioms HasOrder.dirk_window_weight_add_sixteen_field
#print axioms HasOrder.dirk_window_weight_add_sixteen_ring
#print axioms field_endpoints
#print axioms ring_endpoints
