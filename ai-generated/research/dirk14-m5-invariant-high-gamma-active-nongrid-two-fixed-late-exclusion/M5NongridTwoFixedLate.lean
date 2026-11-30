module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5NongridTwoFixedLate

open Lean.Grind

variable {R : Type} [CommRing R]

theorem pivotIsPositiveSquare (s : R) :
    4*(s^2-9*s+26)=(2*s-9)^2+23 := by
  grind only

theorem endpointPivot (s : R) :
    (-24*(s-4)*(s-5))*(6*(s-4))
    - (6*(s-7)*(s-6)*(s-5)-36*(s-4)*(s-5)^2)*6
      =36*(s-2)*(s-7)*(s-5) := by
  grind only

theorem realEndpointPair (a₀ a₁ b₀ b₁ r₀ r₁ u e : R)
    (h₀ : r₀=u*(b₀-e*a₀)) (h₁ : r₁=u*(b₁-e*a₁)) :
    r₀*a₁-r₁*a₀=u*(b₀*a₁-b₁*a₀) ∧
    r₀*b₁-r₁*b₀=e*u*(b₀*a₁-b₁*a₀) := by
  grind only

theorem paidInternalGauge (r a b u s x v : R)
    (hr : r=u*(b-x*a)) (hv : v=u*(s-x)) :
    r-v*a=u*(b-s*a) ∧ s*r-v*b=x*u*(b-s*a) := by
  grind only

theorem homogeneousQuadratic (d l c m j x : R) (hj : j=x*m) :
    4*d*j^2+2*l*j*m+c*m^2=m^2*(4*d*x^2+2*l*x+c) := by
  grind only

theorem homogeneousCubic (d q₂ q₁ q₀ m j x : R) (hj : j=x*m) :
    8*d*j^3+4*q₂*j^2*m+2*q₁*j*m^2+q₀*m^3
      = m^3*(8*d*x^3+4*q₂*x^2+2*q₁*x+q₀) := by
  grind only

end RKResearch.DIRK14.M5NongridTwoFixedLate

#print axioms RKResearch.DIRK14.M5NongridTwoFixedLate.endpointPivot
#print axioms RKResearch.DIRK14.M5NongridTwoFixedLate.realEndpointPair
#print axioms RKResearch.DIRK14.M5NongridTwoFixedLate.paidInternalGauge
#print axioms RKResearch.DIRK14.M5NongridTwoFixedLate.homogeneousQuadratic
