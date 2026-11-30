module
public import Init.Grind

@[expose] public section

namespace SDIRK7.ExceptionalSpacing
open Lean.Grind

/-- Three quadratic equations with one common affine root have a singular
    coefficient matrix, including all polynomial degree drops. -/
theorem threeRowsSingular {K : Type} [CommRing K]
    (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ t : K)
    (ha : a₀+a₁*t+a₂*t^2=0) (hb : b₀+b₁*t+b₂*t^2=0)
    (hc : c₀+c₁*t+c₂*t^2=0) :
    a₀*(b₁*c₂-b₂*c₁)-a₁*(b₀*c₂-b₂*c₀)+a₂*(b₀*c₁-b₁*c₀)=0 := by
  calc
    _ = (b₁*c₂-b₂*c₁)*(a₀+a₁*t+a₂*t^2) +
      (c₁*a₂-c₂*a₁)*(b₀+b₁*t+b₂*t^2) +
      (a₁*b₂-a₂*b₁)*(c₀+c₁*t+c₂*t^2) := by grind
    _ = 0 := by rw [ha,hb,hc]; grind

#print axioms threeRowsSingular
end SDIRK7.ExceptionalSpacing
end
