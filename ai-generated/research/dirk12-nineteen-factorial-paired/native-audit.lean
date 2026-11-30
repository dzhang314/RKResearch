module

public import RKCert.ReviewedNative.DIRK12FactorialNineteenFlag

@[expose] public section

open RKResearch
open RKResearch.Certified.DIRK12FactorialNineteenFlag
open scoped Matrix

example {R : Type*} [CommRing R] [Nontrivial R] (h : IsUnit (Nat.factorial 12:R)) :
    ∃ (U : Matrix (Fin 19) (Fin 19) R) (w : Fin 19→R),
      U.IsLowerTriangular ∧ U 0 0=0 ∧ (60:R)*U 1 1=1 ∧
      HasOrder 12 U w ∧ ¬ HasOrder 13 U w :=
  exists_exact_factorial h

#check @exists_exact_factorial
#print axioms RKResearch.Certified.DIRK12FactorialNineteenFlag.exists_exact_factorial
#print axioms RKResearch.Certified.ScaledIntegerFlagReplay.transport

example : ¬ D.toNat ∣ (Nat.factorial 12)^4 := by decide +kernel
