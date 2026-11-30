module

public import RKCert.ReviewedNative.DIRK12EighteenFiniteCharacteristic

@[expose] public section

open RKResearch
open RKResearch.Certified.DIRK12EighteenPortfolio
open scoped Matrix

example {R : Type*} [CommRing R] [Nontrivial R] [IsLocalRing R]
    (h : IsUnit (Nat.factorial 12:R)) :
    ∃ (A : Matrix (Fin 18) (Fin 18) R) (b : Fin 18→R),
      A.IsLowerTriangular ∧ A 0 0=0 ∧ (60:R)*A 1 1=1 ∧
      HasOrder 12 A b ∧ ¬ HasOrder 13 A b :=
  exists_exact_local h

example {R : Type*} [CommRing R] [Nontrivial R] (h : IsUnit (Nat.factorial 12:R))
    (hc : ∀ x : R, ∃ e w : R, e*e=e ∧ IsUnit w ∧ x=e+w) :
    ∃ (A : Matrix (Fin 18) (Fin 18) R) (b : Fin 18→R),
      A.IsLowerTriangular ∧ A 0 0=0 ∧ (60:R)*A 1 1=1 ∧
      HasOrder 12 A b ∧ ¬ HasOrder 13 A b :=
  exists_exact_clean h hc

example {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ} [CharP R p]
    (hp : p≠0) (h : IsUnit (Nat.factorial 12:R)) :
    ∃ (A : Matrix (Fin 18) (Fin 18) R) (b : Fin 18→R),
      A.IsLowerTriangular ∧ A 0 0=0 ∧ (60:R)*A 1 1=1 ∧
      HasOrder 12 A b ∧ ¬ HasOrder 13 A b :=
  exists_exact_positive_characteristic hp h

#check @exists_exact_local
#check @exists_exact_clean
#check @exists_exact_positive_characteristic
#print axioms RKResearch.Certified.DIRK12EighteenPortfolio.exists_exact_local
#print axioms RKResearch.Certified.DIRK12EighteenPortfolio.exists_exact_clean
#print axioms RKResearch.Certified.DIRK12EighteenPortfolio.exists_exact_positive_characteristic
