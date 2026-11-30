module

public import Init

/-! Cleared primitive receipts for the genuine rooted dense-six decoder floor.
    These do not depend on ordering or characteristic-zero arithmetic. -/

@[expose] public section
namespace RKResearch.Certified.DIRK12DenseSixRankCore

section
variable {R : Type u} [Lean.Grind.CommRing R]

-- These are sixty times the primitives of X(X-a)(X-b) and its X lift.
def j3 (a b t : R) : R := 15*t^4 - 20*(a+b)*t^3 + 30*a*b*t^2
def j4 (a b t : R) : R := 12*t^5 - 15*(a+b)*t^4 + 20*a*b*t^3

theorem first_clock_prim3 (a b : R) : j3 a b a = 5*a^3*(2*b-a) := by
  unfold j3
  grind

theorem first_clock_prim4 (a b : R) : j4 a b a = a^4*(5*b-3*a) := by
  unfold j4
  grind

theorem simultaneous_zero_guard (a b : R) :
    3*a*j3 a b a - 5*j4 a b a = 5*a^4*b := by
  unfold j3 j4
  grind

theorem same_clock_cleared (a t : R) :
    2*(3*a^2*t-a^3) - 3*a*(2*a*t-a^2) = a^3 := by grind

end

#print axioms first_clock_prim3
#print axioms first_clock_prim4
#print axioms simultaneous_zero_guard
#print axioms same_clock_cleared

end RKResearch.Certified.DIRK12DenseSixRankCore
