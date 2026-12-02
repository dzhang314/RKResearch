module

public import RKCert.ReviewedNative.SDIRKNineSharp

public section
open RKResearch

example : IsLeast {s : ℕ | ∃ (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s→ℝ) (g : ℝ),
    A.IsLowerTriangular ∧ (∀ i,A i i=g) ∧ g≠0 ∧ HasOrder 9 A b} 13 :=
  Certified.strictSDIRK_order_nine_isLeast_real

example : ∃ (A : Matrix (Fin 13) (Fin 13) ℝ) (b : Fin 13→ℝ) (g : ℝ),
    A.IsLowerTriangular ∧ (∀ i,A i i=g) ∧ 0<g ∧ HasOrder 9 A b ∧ ¬HasOrder 10 A b :=
  Certified.strictSDIRK_order_nine_exact_real

#print axioms RKResearch.Certified.SDIRK9Graded.exists_archived_real_order_nine
#print axioms RKResearch.Certified.strictSDIRK_order_nine_exact_real
#print axioms RKResearch.Certified.strictSDIRK_order_nine_isLeast_real
