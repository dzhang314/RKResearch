module

public import Init

/-! Cleared low and top arithmetic for a shifted epsilon one-head suffix.
    A separate proof identifies the scalar inputs as literal matrix actions. -/

@[expose] public section
namespace RKResearch.Certified.DIRK12ShiftedEpsilonCore

section
variable {R : Type u} [Lean.Grind.CommRing R]

theorem shifted_low_action (y g w1 w3 t Kg Kw1 Kw3 : R)
    (hg : 4*Kg = y*g) (h1 : 2*Kw1 = y*w1)
    (h3 : 2*Kw3 = y*w3+3*y*g) :
    2*(6*Kg+Kw3-t^2*Kw1) = y*(6*g+w3-t^2*w1) := by
  grind

theorem shifted_top_change (t I2 I3 : R) :
    (-3*t^2*I2+2*t^2*I3) - (-3*t^2*(I2-I3)) = -(t^2*I3) := by grind

theorem strict_two_live_row (c d a b ec ed : R) :
    (a*c*ec+b*d*ed) - d*(a*ec+b*ed) = (c-d)*a*ec := by grind

theorem reflected_pair_cancellation (c d Qc J k : R) :
    6*d*(-Qc)*J*k - c*Qc*(-J) = -(Qc*J)*(6*d*k-c) := by grind

end

#print axioms shifted_low_action
#print axioms shifted_top_change
#print axioms strict_two_live_row
#print axioms reflected_pair_cancellation

end RKResearch.Certified.DIRK12ShiftedEpsilonCore
