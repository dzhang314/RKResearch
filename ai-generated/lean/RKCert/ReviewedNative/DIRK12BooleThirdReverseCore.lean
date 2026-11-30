module

public import Init

@[expose] public section

namespace RKCert.ReviewedNative.DIRK12BooleThirdReverseCore

variable {R : Type u} [Lean.Grind.CommRing R]

/-- After subtracting the pure cubic response, the third paid row
contains a single possible nontrapezoidal read. The expression is cleared. -/
theorem third_nontrapezoidal (a b c h : R) :
    3*c^4 + 18*c*h - 4*(a+b)*c^3 - 12*(a+b)*h + 6*a*b*c^2 -
      3*c^2*(c-a)*(c-b) =
    (18*c-12*(a+b))*h-c^2*(c*(a+b)-3*a*b) := by
  grind

theorem moving_clock_mobius (j0 j1 j2 t u : R)
    (hs : j2-(t+u)*j1+t*u*j0 = 0) :
    (t*j0-j1)*u = t*j1-j2 := by grind

#print axioms third_nontrapezoidal
#print axioms moving_clock_mobius
end RKCert.ReviewedNative.DIRK12BooleThirdReverseCore
