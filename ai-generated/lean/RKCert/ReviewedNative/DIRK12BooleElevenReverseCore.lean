module

public import Init

@[expose] public section

namespace RKCert.ReviewedNative.DIRK12BooleElevenReverseCore

variable {R : Type u} [Lean.Grind.CommRing R]

/-- On a nontrapezoidal second literal body, the four cleared power
comparisons leave these two factors. This eliminates its diagonal. -/
theorem second_body_phase (a b d : R)
    (hp : a-2*b+6*d = 0) (hq : (a+b)*(b-4*d) = 0) :
    (a+b)*(2*a-b) = 0 := by
  calc
    _ = 3*((a+b)*(b-4*d))+2*(a+b)*(a-2*b+6*d) := by grind
    _ = 0 := by rw [hp,hq]; grind

#print axioms second_body_phase
end RKCert.ReviewedNative.DIRK12BooleElevenReverseCore
