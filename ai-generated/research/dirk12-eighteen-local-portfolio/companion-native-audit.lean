module

public import RKCert.ReviewedNative.DIRK12RationalEighteenCompanionFlag

@[expose] public section

open RKResearch
open RKResearch.Certified.DIRK12RationalEighteenCompanionFlag
open scoped Matrix

example {R : Type*} [CommRing R] [Nontrivial R] (h : IsUnit (D:R)) :
    ∃ (U : Matrix (Fin 18) (Fin 18) R) (w : Fin 18→R),
      U.IsLowerTriangular ∧ U 0 0=0 ∧ (60:R)*U 1 1=1 ∧
      HasOrder 12 U w ∧ ¬ HasOrder 13 U w :=
  exists_exact_localization h

#check @exists_exact_localization
#print axioms RKResearch.Certified.DIRK12RationalEighteenCompanionFlag.exists_exact_localization
#print axioms RKResearch.Certified.ScaledIntegerFlagReplay.transport

#check D_literal
