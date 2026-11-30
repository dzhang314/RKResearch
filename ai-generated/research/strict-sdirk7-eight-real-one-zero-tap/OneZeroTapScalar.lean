module

public import Init.Grind

@[expose] public section

namespace SDIRK7OneZeroTap
open Lean.Grind

theorem laguerreStarRemainder {K : Type} [CommRing K] (s x : K) :
    (x^3-9*x^2+18*x-6)-((5*s-6)-(s+2)*x) =
      (x-5)*(x^2-4*x+s) := by grind

/-- Exact monic division when the discarded specializations are earned by
separate physical/scalar arguments. No nonzero element is canceled here. -/
theorem cubicTwoRoots {K : Type} [CommRing K] (a b c d s : K)
    (r2 : a+2*b+4*c+8*d=0) (r3 : a+3*b+9*c+27*d=0) :
    a+b*s+c*s^2+d*s^3=(s-2)*(s-3)*(c+5*d+d*s) := by
  have h : a+b*s+c*s^2+d*s^3-(s-2)*(s-3)*(c+5*d+d*s) =
      (3-s)*(a+2*b+4*c+8*d)+(s-2)*(a+3*b+9*c+27*d) := by grind
  rw [r2,r3] at h
  grind

#print axioms laguerreStarRemainder
#print axioms cubicTwoRoots
end SDIRK7OneZeroTap

