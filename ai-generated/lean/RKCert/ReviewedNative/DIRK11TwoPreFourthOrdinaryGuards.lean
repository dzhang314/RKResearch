module

/-! Cleared ordinary calibration equations for two ghosts before the fourth. -/@[expose] public section
namespace RKResearch.DIRK11TwoPreFourthOrdinaryGuards
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The actual weighted quartic and degree-five pair isolate the affine
calibration's leader, including a coinciding clock. -/
theorem factor_fourth_leader (d R₀ I K J eps H U gamma : R)
    (low : d*R₀=I+K*gamma) (high : d*R₀-J=U*K*gamma+eps*H) :
    K*(1-U)*gamma=J-I+eps*H := by
  have h : I+K*gamma-J=U*K*gamma+eps*H := by
    rw [←low]
    exact high
  calc
    _=(I+K*gamma-J)-(U*K*gamma+eps*H)+(J-I+eps*H) := by grind
    _=_ := by rw [h]; grind

/-- Clear the actual ordinary-only equation when U is one at the fourth. -/
theorem affine_loss_column (x s I J H eps U : R)
    (shape : U=1+s*(x-1))
    (paid : eps*H-U*I= -J) :
    eps*H+J-I=s*(x-1)*I := by
  rw [shape] at paid
  grind

/-- The exact endpoint-contact quartic factor, independent of order or
any selected real root of the ordinary clock polynomial. -/
theorem endpoint_contact (z : R) :
    (2*z-1)*(66*z^4-132*z^3+84*z^2-18*z+1)
       -(42*z^4-84*z^3+56*z^2-14*z+1)
     =2*(z-1)*(66*z^4-120*z^3+72*z^2-16*z+1) := by
  grind

end RKResearch.DIRK11TwoPreFourthOrdinaryGuards
#print axioms RKResearch.DIRK11TwoPreFourthOrdinaryGuards.factor_fourth_leader
#print axioms RKResearch.DIRK11TwoPreFourthOrdinaryGuards.affine_loss_column
#print axioms RKResearch.DIRK11TwoPreFourthOrdinaryGuards.endpoint_contact
