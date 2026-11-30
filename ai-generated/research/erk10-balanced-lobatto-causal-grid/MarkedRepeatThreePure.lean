module

public import Init

@[expose] public section

namespace RKCert.ReviewedNative.ERK10MarkedRepeatThreePure
open Lean.Grind
variable {K : Type} [CommRing K]

/-- The corresponding one- and two-donor cases are included by padding
with coefficients zero at extra distinct labels (or using lower-degree tests). -/
theorem threePureDonors (x y z a b c : K)
    (h₀ : a+b+c=0) (h₁ : x*a+y*b+z*c=0) (h₂ : x^2*a+y^2*b+z^2*c=0) :
    (x-y)*(x-z)*a=0 ∧ (y-x)*(y-z)*b=0 ∧ (z-x)*(z-y)*c=0 := by
  constructor
  · calc
      _ = (x^2*a+y^2*b+z^2*c) - (y+z)*(x*a+y*b+z*c) + y*z*(a+b+c) := by grind only
      _ = 0 := by rw [h₀,h₁,h₂]; grind only
  · constructor
    · calc
        _ = (x^2*a+y^2*b+z^2*c) - (x+z)*(x*a+y*b+z*c) + x*z*(a+b+c) := by grind only
        _ = 0 := by rw [h₀,h₁,h₂]; grind only
    · calc
        _ = (x^2*a+y^2*b+z^2*c) - (x+y)*(x*a+y*b+z*c) + x*y*(a+b+c) := by grind only
        _ = 0 := by rw [h₀,h₁,h₂]; grind only

theorem twoPureDonors (x y a b : K) (h₀ : a+b=0) (h₁ : x*a+y*b=0) :
    (x-y)*a=0 ∧ (y-x)*b=0 := by grind only

end RKCert.ReviewedNative.ERK10MarkedRepeatThreePure
#print axioms RKCert.ReviewedNative.ERK10MarkedRepeatThreePure.threePureDonors
