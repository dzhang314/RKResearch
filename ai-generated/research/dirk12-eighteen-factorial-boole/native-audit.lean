module

public import RKCert.ReviewedNative.DIRK12FactorialBooleEighteenFlag

@[expose] public section

open RKResearch
open RKResearch.Certified.DIRK12FactorialBooleEighteenFlag
open scoped Matrix

example {R : Type*} [CommRing R] [Nontrivial R] (h : IsUnit (Nat.factorial 12:R)) :
    ∃ (U : Matrix (Fin 18) (Fin 18) R) (w : Fin 18→R),
      U.IsLowerTriangular ∧ U 0 0=0 ∧ (24:R)*U 1 1=1 ∧
      HasOrder 12 U w ∧ ¬ HasOrder 13 U w :=
  exists_exact_factorial h

#check @exists_exact_factorial
#print axioms RKResearch.Certified.DIRK12FactorialBooleEighteenFlag.exists_exact_factorial
#print axioms RKResearch.Certified.ScaledIntegerFlagReplay.transport

example : ¬ D.toNat ∣ (Nat.factorial 12)^6 := by decide +kernel
