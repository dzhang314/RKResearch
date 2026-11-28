module

import RKCert.ReviewedNative.DIRK12BooleSeventeenPrimeCRT

@[expose] public section

open RKResearch RKResearch.Certified.DIRK12BooleSeventeenPrimeCRT
open scoped Matrix

example (R : Type*) [CommRing R] [Nontrivial R] (n : Nat) [CharP R n]
    (h : n ∣ 14583127) :
    ∃ (U : Matrix (Fin 17) (Fin 17) R) (w : Fin 17→R),
      U.IsLowerTriangular ∧ U 0 0=0 ∧ (24:R)*U 1 1=1 ∧
      HasOrder 12 U w ∧ ¬ HasOrder 13 U w :=
  exactOverDivisor R n h

example (F : Type*) [Field F] (h : IsUnit (Nat.factorial 12:F)) :
    ∃ (U : Matrix (Fin 17) (Fin 17) F) (w : Fin 17→F),
      U.IsLowerTriangular ∧ U 0 0=0 ∧ (24:F)*U 1 1=1 ∧
      HasOrder 12 U w ∧ ¬ HasOrder 13 U w :=
  exactAllAdmissibleFields F h

#check @exactOverDivisor
#check @exactAllAdmissibleFields
#print axioms RKResearch.Certified.DIRK12BooleSeventeenPrimeCRT.exactOverDivisor
#print axioms RKResearch.Certified.DIRK12BooleSeventeenPrimeCRT.exactAllAdmissibleFields
