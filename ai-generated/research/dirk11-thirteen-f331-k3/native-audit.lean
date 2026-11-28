module

import RKCert.ReviewedNative.DIRK11ThirteenF331

@[expose] public section

open RKResearch
open scoped Matrix

example (R : Type*) [CommRing R] [Nontrivial R] [CharP R 331] :
    ∃ (A : Matrix (Fin 13) (Fin 13) R) (b : Fin 13 → R),
      A.IsLowerTriangular ∧ A 0 0 = 0 ∧ (212 : R) * A 1 1 = 1 ∧
      HasOrder 11 A b ∧ ¬ HasOrder 12 A b :=
  RKResearch.Certified.DIRK11ThirteenF331.exact_over_char331 R

#check @RKResearch.Certified.DIRK11ThirteenF331.exact_over_char331
#print axioms RKResearch.Certified.DIRK11ThirteenF331.exact_over_char331
