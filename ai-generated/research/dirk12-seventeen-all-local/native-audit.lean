module

import RKCert.ReviewedNative.DIRK12AllLocal

@[expose] public section

open RKResearch
open scoped Matrix

example (R : Type*) [CommRing R] [IsLocalRing R] (hF : IsUnit (Nat.factorial 12 : R)) :
    ∃ (U : Matrix (Fin 17) (Fin 17) R) (w : Fin 17 → R),
      U.IsLowerTriangular ∧ U 0 0 = 0 ∧ (24:R) * U 1 1 = 1 ∧
      HasOrder 12 U w ∧ ¬ HasOrder 13 U w :=
  RKResearch.Certified.DIRK12AllLocal.exact17 R hF

#check @RKResearch.Certified.DIRK12AllLocal.exact17
#print axioms RKResearch.Certified.DIRK12AllLocal.exact17
