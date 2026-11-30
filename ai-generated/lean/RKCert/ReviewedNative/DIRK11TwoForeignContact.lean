module

/-! Cleared scalar rules for the two genuine foreign-head DIRK11 chart. -/@[expose] public section
namespace RKResearch.DIRK11TwoForeignContact
open Lean.Grind
variable {R : Type} [CommRing R]

theorem rho_numerator (x t s c rho : R) :
    (x-rho)*(x^2+(t+rho)*x+s+t*rho+rho^2) =
        (x^3+t*x^2+s*x+c)-(rho^3+t*rho^2+s*rho+c) := by grind

theorem affine_numerator (x t s c l0 l1 : R) :
    (l0+l1*x)*(l1^2*x^2+(t*l1^2-l0*l1)*x+l0^2-t*l0*l1+s*l1^2) =
        l1^3*(x^3+t*x^2+s*x+c)+(l0^3-t*l0^2*l1+s*l0*l1^2-c*l1^3) := by grind

/-- The potentially large parameter terms of the residue at infinity
cancel before the degree bound is applied. -/
theorem infinity_cancel (t f1 l0 l1 rho a2 a1 a0 : R) :
    let d := l0-rho*l1
    let d4 := t*l1+d
    let d3 := t*d+f1*l1-rho*l0
    (a2*f1+a1*t+a0)*l1^2-(a2*t+a1)*d4*l1+a2*(d4^2-d3*l1) =
        a0*l1^2-a1*d*l1+a2*(d^2+rho*l0*l1) := by
  dsimp
  grind

/-- Primitive of the anchored nodal polynomial with an unavailable head.
All original denominators have been multiplied by 60. -/
theorem missing_head_primitive (a p q : R) :
    12*a^5-15*(p+q+a)*a^4+20*(p*q+(p+q)*a)*a^3-30*p*q*a^3 =
      a^3*(-3*a^2+5*a*(p+q)-10*p*q) := by grind

/-- The first physical fourth head fixes the grade-four pure coefficient. -/
theorem first_head_residual (p xi : R) :
    4*(p+xi)*p^3-6*xi*p*p^2-3*p^4=p^3*(p-2*xi) := by grind

end RKResearch.DIRK11TwoForeignContact
#print axioms RKResearch.DIRK11TwoForeignContact.rho_numerator
#print axioms RKResearch.DIRK11TwoForeignContact.affine_numerator
#print axioms RKResearch.DIRK11TwoForeignContact.infinity_cancel
#print axioms RKResearch.DIRK11TwoForeignContact.missing_head_primitive
#print axioms RKResearch.DIRK11TwoForeignContact.first_head_residual
