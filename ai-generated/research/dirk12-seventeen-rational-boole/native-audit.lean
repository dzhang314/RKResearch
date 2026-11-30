module

public import RKCert.ReviewedNative.DIRK12RationalBooleSeventeenFlag

@[expose] public section

open RKResearch
open RKResearch.Certified.DIRK12RationalBooleSeventeenFlag
open scoped Matrix

example {R : Type*} [CommRing R] [Nontrivial R]
    (h : IsUnit (5039374016687003004211200:R)) :
    ∃ (U : Matrix (Fin 17) (Fin 17) R) (w : Fin 17→R),
      U.IsLowerTriangular ∧ U 0 0=0 ∧ (24:R)*U 1 1=1 ∧
      HasOrder 12 U w ∧ ¬ HasOrder 13 U w :=
  exists_exact_localization (by simpa only [D,Int.cast_ofNat] using h)

example : D = 5039374016687003004211200 := rfl

example {R : Type*} [Field R] [CharZero R] :
    ∃ (U : Matrix (Fin 17) (Fin 17) R) (w : Fin 17→R),
      U.IsLowerTriangular ∧ U 0 0=0 ∧ (24:R)*U 1 1=1 ∧
      HasOrder 12 U w ∧ ¬ HasOrder 13 U w :=
  exists_exact_localization (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr check_D_pos))

#check @exists_exact_localization
#print axioms RKResearch.Certified.DIRK12RationalBooleSeventeenFlag.exists_exact_localization
#print axioms RKResearch.Certified.ScaledIntegerFlagReplay.transport
