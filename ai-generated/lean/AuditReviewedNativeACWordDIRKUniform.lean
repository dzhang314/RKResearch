module

import RKCert.ReviewedNative.ACWordDIRKUniform

open RKResearch.Certified.Graded

#check @HasACWordOrder.dirk_uniform_stages_field
#check @HasACWordOrder.dirk_uniform_stages

/-- The order-eleven lower bound over a ring, with word order only. -/
private theorem word_only_dirk_eleven_ring {R : Type*} [CommRing R] [Nontrivial R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ha : A.IsLowerTriangular) (h : HasACWordOrder 11 A b) : 13 ≤ s :=
  h.dirk_uniform_stages ha (by decide)

/-- The first order to which the uniform field argument applies. -/
private theorem word_only_dirk_five_field {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ha : A.IsLowerTriangular) (h : HasACWordOrder 5 A b) : 4 ≤ s :=
  h.dirk_uniform_stages_field ha (by decide)

#print axioms HasACWordOrder.dirk_uniform_stages_field
#print axioms HasACWordOrder.dirk_uniform_stages
#print axioms word_only_dirk_eleven_ring
#print axioms word_only_dirk_five_field
