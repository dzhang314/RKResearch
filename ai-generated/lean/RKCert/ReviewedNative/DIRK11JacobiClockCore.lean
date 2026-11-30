module

/-! Exact cleared Jacobi-clock identities in the normalized DIRK11 proof. -/@[expose] public section
namespace RKResearch.DIRK11JacobiClockCore
open Lean.Grind
variable {R : Type} [CommRing R]

theorem cleared_primitive_ratio (r s x : R) :
    (2*r+3)*(3*x^5+5*r*x^4+10*s*x^3) -
      ((4*r+3)*x-r)*(3*x^4+4*r*x^3+6*s*x^2) +
      6*r*x*(x-1)*(x^3+r*x^2+s*x) =
      2*x^3*((r+6)*s-r^2) := by
  grind

theorem cleared_ghost_clock (r q : R)
    (h : (4*r+3)*q-r = 5*(2*r+3)*(q-1)) :
    3*(2*(r+2)*q-(3*r+5))=0 := by
  calc
    3*(2*(r+2)*q-(3*r+5)) =
      5*(2*r+3)*(q-1)-((4*r+3)*q-r) := by grind
    _ = 0 := by rw [h]; grind

end RKResearch.DIRK11JacobiClockCore
#print axioms RKResearch.DIRK11JacobiClockCore.cleared_primitive_ratio
#print axioms RKResearch.DIRK11JacobiClockCore.cleared_ghost_clock
