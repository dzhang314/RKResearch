module
import RKCert.ReviewedNative.ERK7FixedPrefixTen

open RKResearch RKResearch.Certified
open ERK7FixedPrefixTen

#check @explicit
#check @physical_prefix
#check @order_seven
#check @bush_defect
#check @not_order_eight
#check @denom_unit
#check @exact_extension_iff
#print axioms physical_prefix
#print axioms order_seven
#print axioms bush_defect
#print axioms exact_extension_iff

example (R : Type*) [CommRing R] [Nontrivial R] (h : IsUnit (Nat.factorial 7 : R)) :
    ∃ d : R, HasOrder 6 (ERK6FactorialSeven.A d) (ERK6FactorialSeven.b d) ∧
      ¬ HasOrder 7 (ERK6FactorialSeven.A d) (ERK6FactorialSeven.b d) ∧
      ∃ X : Matrix (Fin 10) (Fin 10) R, ∃ w : Fin 10 → R,
        X.submatrix (Fin.castAdd 3) (Fin.castAdd 3) = ERK6FactorialSeven.A d ∧
        ERK X ∧ HasOrder 7 X w ∧ ¬ HasOrder 8 X w := by
  obtain ⟨d, hd, e⟩ := exact_extension_iff.mpr h
  exact ⟨d, ERK6FactorialSeven.order_six d hd, ERK6FactorialSeven.not_order_seven d hd, e⟩
