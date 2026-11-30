module

/-! Fixed-cap arithmetic gates for the exact common K2/K3 clock projection. -/@[expose] public section
namespace RKResearch.DIRK11WeightedFirstTwoGhostDegree360
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The two actual roots of the diagonal quadratic turn the
symmetric wedge into this cleared word, with no division by a formal
leader. Each l coefficient is affine in the first clock. -/
theorem symmetric_two_root_projection
    (r s l0 l1 l2 w01 w02 w03 w12 w13 w23 : R)
    (h0 : l0=l2*r*s) (h1 : l1=-(l2*(r+s))) :
    w01*l2^2-w02*l1*l2+w03*(l1^2-l0*l2)+w12*l0*l2-w13*l0*l1+w23*l0^2 =
      l2^2*(w01+w02*(r+s)+w03*(r^2+r*s+s^2)+w12*r*s+
        w13*r*s*(r+s)+w23*r^2*s^2) := by
  rw [h0,h1]
  clear h0 h1
  grind

/-- The zero fourth source value is kept in the formal projection:
both terms of the cleared quadratic at r=1 vanish on this guard. -/
theorem fourth_guard_kept (H Q B1 b c : R) (h : B1=0) :
    Q*B1*b-(B1+H*(1-1))*c=0 := by
  rw [h]
  clear h
  grind

end RKResearch.DIRK11WeightedFirstTwoGhostDegree360
#print axioms RKResearch.DIRK11WeightedFirstTwoGhostDegree360.symmetric_two_root_projection
#print axioms RKResearch.DIRK11WeightedFirstTwoGhostDegree360.fourth_guard_kept
