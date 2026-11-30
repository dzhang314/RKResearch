module

public import RKCert.ReviewedNative.DIRK12TwoCopiesF13

@[expose] public section
open RKResearch
open RKResearch.Certified.DIRK12TwoCopiesF13
open scoped Matrix
example (R : Type*) [CommRing R] [Nontrivial R] [CharP R 13] :
    ∃ (U : Matrix (Fin 18) (Fin 18) R) (w : Fin 18 → R),
      U.IsLowerTriangular ∧ U 0 0=0 ∧ U 1 1=1 ∧ HasOrder 12 U w ∧ ¬ HasOrder 13 U w :=
  exactOverCharacteristicThirteen R
#check @exactOverCharacteristicThirteen
#print axioms RKResearch.Certified.DIRK12TwoCopiesF13.exactOverCharacteristicThirteen
