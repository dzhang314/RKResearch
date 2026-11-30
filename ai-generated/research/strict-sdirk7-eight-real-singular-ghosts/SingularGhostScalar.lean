module

public import Init.Grind

@[expose] public section

namespace SDIRK7SingularGhost
open Lean.Grind

theorem singularTapCoefficient {K : Type} [CommRing K] (u : K) :
    (-2+u+4*u^2-u^3)-4*u=(u-2)*(1+2*u-u^2) := by grind

/-- Exact multiplication of the stage-three singular tap read; the
nonzero physical spacing is canceled separately over a field. -/
theorem singularAdvance {K : Type} [CommRing K]
    (u r : K) (h : 4*u*r=2*u*(3*u-2)) :
    (2*u)*(2*(2*u-r)-(u+2))=0 := by
  have e : (2*u)*(2*(2*u-r)-(u+2))=2*u*(3*u-2)-4*u*r := by grind
  rw [e,h]
  grind

/-- Affine recovery in the paid square, preserving every potential
zero factor until the separate exact guard test. -/
theorem affineRecovery {K : Type} [CommRing K]
    (x x2 x3 a b R2 R3 W2 W3 g2 g3 d : K)
    (h2 : (a+b*x2)*R2=d*W2*g2)
    (h3 : (a+b*x3)*R3=d*W3*g3) :
    (x3-x2)*(a+b*x)*R2*R3 =
      d*((x3-x)*W2*g2*R3+(x-x2)*W3*g3*R2) := by
  have e : (x3-x2)*(a+b*x)*R2*R3=
      (x3-x)*((a+b*x2)*R2)*R3+(x-x2)*((a+b*x3)*R3)*R2 := by grind
  rw [e,h2,h3]
  grind

#print axioms singularTapCoefficient
#print axioms singularAdvance
#print axioms affineRecovery

end SDIRK7SingularGhost

