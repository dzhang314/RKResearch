module

public import Init

@[expose] public section

namespace RKCert.Research.SDIRKEightAsymmetricSingletonPivotCore

variable {R : Type u} [Lean.Grind.CommRing R]

theorem consecutive_paid_bezout (x m : R) :
    (105*x^3-55*m^2*x)*(5*x^3-3*m^2*x) +
      (4*m^2-15*x^2)*(35*x^4-30*m^2*x^2+3*m^4) = 12*m^6 := by
  grind

/-- The split of the paid singleton polynomial when the literal
quartic agrees with the product of the two front interpolants. -/
theorem split_singleton (l q t m n b a : R)
    (hl : l = q*t) (ha : a = q-b*t) :
    l*m^2-a*m*n-b*n^2 = (t*m-n)*(q*m+b*n) := by
  rw [hl, ha]
  grind

#print axioms consecutive_paid_bezout
#print axioms split_singleton
end RKCert.Research.SDIRKEightAsymmetricSingletonPivotCore
